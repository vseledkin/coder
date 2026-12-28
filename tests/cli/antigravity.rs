//! Exercise the regular model picker against a local ACP child and HTTP route.

// Rust guideline compliant 2026-08-12

use super::{terminal::Terminal, *};
use std::os::unix::fs::PermissionsExt;

// No network, Google credentials, user config or installed agy. Record only the
// synthetic ACP requests, independently of what the terminal says happened.
const SERVER: &str = r#"#!/usr/bin/python3 -I
import sys, json, os, pathlib
home = pathlib.Path.home()
assert 'LOCAL_KEY' not in os.environ
if sys.argv[1:] == ['acp', '--login']:
    assert pathlib.Path.cwd() != home
    (home/'login').touch()
    sys.exit(int((home/'fail').exists()))
assert sys.argv[1:] == ['acp'] and (home/'login').exists()
model = 'other'
def receive():
    line = sys.stdin.readline()
    if not line: sys.exit(0)
    with (home/'rpc').open('a') as log: log.write(line)
    return json.loads(line)
def send(**msg): print(json.dumps(dict(jsonrpc='2.0', **msg)),flush=True)
def config():
    return [dict(id='model',currentValue=model,options=[dict(value='other'),dict(value='twin'),dict(value='twin')])]
while True:
    msg = receive()
    method, p = msg['method'], msg['params']
    if method == 'initialize':
        assert p['protocolVersion'] == 1 and not p['clientCapabilities']
        result = dict(protocolVersion=1)
    elif method == 'session/new':
        assert not p['mcpServers'] and pathlib.Path(p['cwd']).resolve() == pathlib.Path.cwd()
        result = dict(sessionId='fake',configOptions=config(),private='must-not-persist')
    elif method == 'session/set_config_option':
        assert p['sessionId']=='fake' and p['configId']=='model'
        model = p['value']
        result = dict(configOptions=config())
    elif method == 'session/prompt':
        assert p['sessionId']=='fake'
        text = p['prompt'][0]['text']
        def update(text):
            send(method='session/update',params=dict(sessionId='fake', update=dict(sessionUpdate='agent_message_chunk',content=dict(type='text',text=text))))
        if text == 'stop here':
            update('waiting for cancellation')
            assert receive()['method']=='session/cancel'
            sys.exit(0)
        if text == 'broken':
            print('invalid synthetic-secret',flush=True)
            sys.exit(0)
        if text == 'agent only':
            options = [dict(kind=k,optionId=k) for k in ['allow_always','allow_once','reject_once']]
            send(method='session/request_permission',id=99,params=dict(sessionId='fake',options=options,toolCall=dict(title='Synthetic operation')))
            decision = receive()['result']['outcome']
            assert decision == dict(outcome='selected',optionId='reject_once')
        update('agent reply ')
        update(model)
        result = dict(stopReason='end_turn')
    else: raise AssertionError()
    send(id=msg['id'],result=result)
"#;

fn fake(f: &Fixture, args: &[&str]) -> Command {
    let path = f.home.path().join("agy");
    fs::write(&path, SERVER).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o700)).unwrap();
    let mut cmd = f.cmd(args);
    cmd.env("PATH", format!("{}:/usr/bin:/bin", f.home.path().display()))
        .env("LOCAL_KEY", "synthetic-secret");
    cmd
}

fn trace(f: &Fixture) -> Vec<Value> {
    fs::read_to_string(f.home.path().join("rpc"))
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

#[test]
fn shared_model_routes_by_login_and_preserves_parked_history() {
    let f = Fixture::new();
    let home =
        json!({"api_base":f.base,"model":"twin","session_titles":"off","api_key_env":"LOCAL_KEY"});
    fs::write(f.home.path().join("config.json"), home.to_string()).unwrap();
    let mut t = Terminal::run(&mut fake(&f, &[]), 24, 96);
    t.wait("Ask anything");
    t.send("native only\r");
    reply(f.request("/responses"), 200, text("original answer"));
    t.wait("original answer");
    t.wait("shortcuts");
    t.send("/login antig");
    t.wait("❯ /login antigravity");
    t.send("\r");
    t.wait("Google sign-in completed");
    assert_eq!(f.read("antigravity.json"), json!(["other", "twin"]));
    assert_eq!(f.read("config.json"), home);
    assert!(!f.home.path().join("auth.json").exists());
    t.send("/model\r");
    reply(f.request("/models"), 200, json!({"data":[{"id":"twin"}]}));
    t.wait("Google login · Antigravity");
    t.wait("API key · Current connection");
    let screen = t.visible();
    let twin = |label: &str| {
        screen
            .lines()
            .any(|line| line.contains("/model twin") && line.contains(label))
    };
    let labels = vec![
        screen.matches("/model twin").count() as u64,
        twin("✓ API key").into(),
        twin("Google login").into(),
    ];
    t.send("antigravity\x1b[B\r");
    t.wait("Start Google Antigravity?");
    t.send("\r");
    t.wait("shortcuts");
    let sessions = |calls: &[Value]| {
        calls
            .iter()
            .filter(|v| v["method"] == "session/new")
            .count() as u64
    };
    let declined = sessions(&trace(&f));
    t.send("\x1bpantigravity\x1b[B\r");
    t.wait("Start Google Antigravity?");
    t.send("\x1b[B\r");
    t.wait("Google manages this chat");
    t.wait("shortcuts");
    let mut window = scope_window::Lease::acquire(f.home.path())
        .unwrap()
        .unwrap();
    t.send("/coderscope\r");
    t.wait("Live graphs require a local Sigil program");
    t.wait("Requested Sessions refresh");
    assert!(window.requested());
    t.send("/compact\r");
    t.wait("Command not offered");
    t.send("agent only\r");
    t.wait("Antigravity requests permission");
    t.send("\r");
    t.wait("agent reply twin");
    t.wait("shortcuts");
    t.send("\x1bp");
    t.wait("✓ Google login · Antigravity");
    t.send("other\r");
    t.wait("Antigravity · Google login · other");
    t.wait("shortcuts");
    t.send("next agent turn\r");
    t.wait("agent reply other");
    t.wait("shortcuts");
    let calls = trace(&f);
    let prompts: Vec<_> = calls
        .iter()
        .filter(|v| v["method"] == "session/prompt")
        .collect();
    let grants = calls
        .iter()
        .filter(|v| v["id"] == 99 && v["result"]["outcome"]["optionId"] == "reject_once")
        .count();
    let sent = serde_json::to_string(&calls).unwrap();
    assert!(!sent.contains("synthetic-secret"));
    t.send("/model\r");
    t.wait("API key · Current connection");
    t.send("api key\r");
    t.wait("Leave Antigravity?");
    t.send("\x1b[B\r");
    t.wait("original answer");
    t.wait("shortcuts");
    t.send("back in coder\r");
    let mut request = f.request("/responses");
    let authenticated = header(&request, "Authorization") == Some("Bearer synthetic-secret");
    let native = body(&mut request).to_string();
    reply(request, 200, text("native reply"));
    t.wait("native reply");
    t.wait("shortcuts");
    assert!(!t.finish().contains("synthetic-secret"));
    let rows = vec![
        labels,
        vec![
            declined,
            sessions(&calls),
            prompts.len() as u64,
            grants as u64,
        ],
        vec![
            sent.contains("native only").into(),
            sent.contains("agent only").into(),
            native.contains("original answer").into(),
            native.contains("agent only").into(),
            authenticated.into(),
        ],
    ];
    assert_eq!(rows, [vec![2, 1, 1], vec![1, 2, 2, 1], vec![0, 1, 1, 0, 1]]);
    super::design::observe("agentPicker.json", &rows);
}

#[test]
fn failed_google_login_does_not_publish_credentials_or_models() {
    let f = Fixture::new();
    fs::write(f.home.path().join("fail"), "").unwrap();
    let terminal = Terminal::run(&mut fake(&f, &["login", "antigravity"]), 22, 98);
    let (status, _) = terminal.wait_exit();
    assert!(!status.success());
    for name in ["antigravity.json", "auth.json", "rpc"] {
        assert!(!f.home.path().join(name).exists());
    }
}

#[test]
fn agent_only_rechecks_consent_and_never_falls_back_after_failure() {
    let f = Fixture::new();
    let login = Terminal::run(&mut fake(&f, &["login", "antigravity"]), 22, 98);
    assert!(login.wait_exit().0.success());
    let mut t = Terminal::run(&mut fake(&f, &[]), 22, 98);
    t.wait("Ask anything");
    let select = |t: &mut Terminal| {
        t.send("\x1bp");
        t.wait("❯ /model other");
        t.send("\r");
        t.wait("Start Google Antigravity?");
    };
    select(&mut t);
    fs::write(f.home.path().join("antigravity.json"), r#"["other"]"#).unwrap();
    t.send("\x1b[B\r");
    t.wait("Connection changed");
    assert_eq!(trace(&f).len(), 2);
    for (prompt, error) in [
        ("stop here", "Antigravity interrupted"),
        ("broken", "invalid ACP message"),
    ] {
        select(&mut t);
        t.send("\x1b[B\r");
        t.wait("Google manages this chat");
        t.wait("shortcuts");
        t.send(&format!("{prompt}\r"));
        if prompt == "stop here" {
            t.wait("waiting for cancellation");
            t.send("\x1b");
        }
        t.wait(error);
        t.wait("shortcuts");
        t.send("not for the parked connection\r");
        t.wait("Reconnect in /model");
    }
    assert!(!t.finish().contains("synthetic-secret"));
    let calls = trace(&f);
    assert_eq!(
        calls
            .iter()
            .filter(|v| v["method"] == "session/prompt")
            .count(),
        2
    );
    assert!(calls.iter().any(|v| v["method"] == "session/cancel"));
    assert!(
        !serde_json::to_string(&calls)
            .unwrap()
            .contains("not for the parked")
    );
    assert!(
        success(f.cmd(&["logout", "antigravity"]).spawn().unwrap()).contains("removed from Coder")
    );
    assert!(!f.home.path().join("antigravity.json").exists());
}
