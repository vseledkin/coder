-- Drive CodeCompanion's ACP client from a clean, headless Neovim.
local env = vim.env
vim.opt.runtimepath:prepend(env.PLENARY)
vim.opt.runtimepath:prepend(env.CODECOMPANION)
require("codecompanion").setup({})
local Adapter = require("codecompanion.adapters.acp")
local Connection = require("codecompanion.acp")
local adapter = Adapter.new({
  name = "fixture",
  formatted_name = "Fixture",
  type = "acp",
  commands = { default = vim.json.decode(env.AGENT_COMMAND) },
  defaults = {
    timeout = 7000,
    mcpServers = {{
      name = "counter",
      command = env.PYTHON,
      args = { env.COUNTER },
      env = {{ name = "TAG", value = "from-neovim" }},
    }},
  },
  parameters = {
    protocolVersion = 1,
    clientCapabilities = vim.empty_dict(),
    clientInfo = { name = "CodeCompanion.nvim", version = "fixture" },
  },
  roles = { llm = "assistant", user = "user" },
  opts = {},
  env = {},
  handlers = { request = { build_messages = require("codecompanion.adapters.acp.helpers").build_messages } },
})

local function connect()
  local conn = Connection.new({adapter = adapter})
  assert(conn:connect_and_authenticate(), "ACP handshake failed")
  assert(conn:can_load_session(), "agent did not advertise loadSession")
  return conn
end

local function prompt(conn, text, interrupt)
  local result = {text="", updates={}, starts={}}
  local turn = conn:session_prompt({{role="user", content=text, _meta={}}})
  turn:on_message_chunk(function(chunk) result.text = result.text .. chunk end)
  turn:on_tool_call(function(tool) table.insert(result.starts, tool.toolCallId) end)
  turn:on_tool_update(function(tool)
    table.insert(result.updates, tool)
    for _, part in ipairs(tool.content or {}) do
      if part.content and part.content.text == "ready-to-stop" then
        result.running = true
      end
    end
  end)
  turn:on_error(function(err) result.err = err end)
  turn:on_complete(function(stop) result.stop = stop end)
  local handle = turn:send()
  assert(vim.wait(9000, function() return result.stop or result.err or result.running end), vim.inspect(result))
  assert(not result.err, vim.inspect(result.err))
  if interrupt then
    assert(result.running and not result.stop, vim.inspect(result))
    handle.cancel()
    assert(vim.wait(5000, function()
      local response = conn.pending_responses[turn._request_id]
      return response and response[1] and response[1].stopReason == "cancelled"
    end), "agent never acknowledged cancellation")
  else
    assert(result.stop == "end_turn", vim.inspect(result))
  end
  return result
end

local function close(conn)
  conn:disconnect()
  assert(vim.wait(5000, function() return not conn:is_connected() end), "agent did not disconnect")
end

local conn = connect()
assert(conn:ensure_session(), "could not start editor session")
local sid = conn.session_id
local edit = prompt(conn, "Write the note and use the counter.")
assert(edit.text == "Saved note.", vim.inspect(edit))
assert(#edit.starts == 1 and edit.updates[#edit.updates].status == "completed", vim.inspect(edit))
assert(vim.fn.readfile("note.txt")[1] == "written by agent")
prompt(conn, "Start a command I can stop.", true)
local meta = vim.json.decode(table.concat(vim.fn.readfile(env.CODER_HOME .. "/sessions/" .. sid .. "/.state/meta.json"), "\n"))
assert(meta.status == "idle" and meta.finish_summary == vim.NIL, "session did not return to idle after cancellation")
close(conn)

conn = connect()
local replay = {}
assert(conn:load_session(sid, {on_session_update = function(u) table.insert(replay, u) end}))
assert(vim.inspect(replay):find("Saved note.", 1, true), vim.inspect(replay))
assert(prompt(conn, "Continue.").text == "Resumed.")
close(conn)
print("Neovim ACP passed: new, edit, MCP, live command, cancel, reconnect, replay, continue")
