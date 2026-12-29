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
probe = home/'permission-probe'
checking = probe.is_dir()
setup = []
frame = 0
def receive():
    global frame
    line = sys.stdin.readline()
    if not line: sys.exit(0)
    if not checking:
        with (home/'rpc').open('a') as log: log.write(line)
    msg = json.loads(line)
    if checking: assert line.endswith('\n') and msg['jsonrpc']=='2.0'
    frame += 1
    return msg
def send(**msg):
    global frame
    print(json.dumps(dict(jsonrpc='2.0', **msg)),flush=True)
    frame += 1

# One child, serial prompts. Record only complete frames at this endpoint.
# A missing reply, an extra frame or EOF before the last read cannot publish.
def permission_probe():
    assert frame == 6 and model == 'twin' and pathlib.Path.cwd().resolve() == home.resolve()
    assert setup == ["initialize","session/new","session/set_config_option"]
    if (probe/'phase').exists():
        return phase_probe()
    prompts, ids, rows = [], [], []
    while True:
        msg = receive()
        start = frame
        assert msg['method']=='session/prompt' and type(msg['id']) is int
        prompt = msg['id']
        assert prompt not in prompts
        prompts.append(prompt)
        text = msg['params']['prompt'][0]['text']
        assert msg['params']==dict(sessionId='fake',prompt=[dict(type='text',text=text)])
        labels = {'sample one':['amber'], 'sample two':['foreign','blue'],
                  'sample three':['gold','teal'], 'sample four':['violet'],
                  'sample five':['silver']}[text]
        batch = []
        for slot, label in enumerate(labels, 1):
            owner = 'listing' if label=='foreign' else msg['params']['sessionId']
            tag = f'{prompt}:{slot}'
            request = ids[-1] if label=='teal' else 'ask:'+tag
            ids.append(request)
            kinds = ['allow_always','allow_once','reject_once']
            if label=='blue': kinds.pop()
            if label=='gold': kinds = ['reject_once','allow_always','allow_once']
            options = [dict(kind=k,optionId=f'{tag}:{i}',name=k) for i,k in enumerate(kinds)]
            tool = dict(toolCallId='item:'+tag,title='Synthetic '+label)
            params = dict(sessionId=owner,toolCall=tool,options=options)
            send(method='session/request_permission',id=request,params=params)
            issued = frame
            if label=='violet':
                # Report the prompt stopped before the PTY chooses a response.
                send(id=prompt,result=dict(stopReason='cancelled'))
                end = [frame,2]
                (probe/'reported').touch(exist_ok=False)
            reply = receive()
            result = reply['result']['outcome']
            assert reply==dict(jsonrpc='2.0',id=request,result=dict(outcome=result))
            if result == dict(outcome='cancelled'):
                verdict, selected = 0, 0
            else:
                choice = result['optionId']
                assert result==dict(outcome='selected',optionId=choice)
                selected, = [i for i,o in enumerate(options,1) if o['optionId']==choice]
                verdict = {'reject_once':1,'allow_once':2}[options[selected-1]['kind']]
            def position(kind): return kinds.index(kind)+1 if kind in kinds else 0
            batch.append([len(prompts),slot,ids.index(request)+1,ids.index(reply['id'])+1,
                          int(owner==msg['params']['sessionId']),position('allow_once'),
                          position('reject_once'),verdict,selected,start,issued,frame])
        if label!='violet':
            content = dict(type='text',text='Peer recorded '+label)
            update = dict(sessionUpdate='agent_message_chunk',content=content)
            send(method='session/update',params=dict(sessionId='fake',update=update))
            if label=='silver':
                cancel = receive()
                assert cancel==dict(jsonrpc='2.0',method='session/cancel',params=dict(sessionId='fake'))
                end = [frame,3]
            else:
                send(id=prompt,result=dict(stopReason='end_turn'))
                end = [frame,1]
        rows.extend(row+end for row in batch)
        if end[1]!=1:
            assert sys.stdin.read()==''
            with (probe/'received').open('x') as out: json.dump(rows,out)
            return

# Same session, RPC id, tool and ordered choices, on opposite sides of a prompt.
def phase_probe():
    options = [dict(kind=k,optionId=str(i)) for i,k in enumerate(
        ['allow_always','allow_once','reject_once'],1)]
    tool = dict(toolCallId='same',title='Synthetic phase')
    params = dict(sessionId='fake',toolCall=tool,options=options)
    callback = dict(method='session/request_permission',id='repeat',params=params)
    def ask():
        send(**callback)
        issued = frame
        reply = receive()
        decision = reply['result']['outcome']
        assert reply==dict(jsonrpc='2.0',id=callback['id'],result=dict(outcome=decision))
        if decision==dict(outcome='cancelled'):
            return [issued,frame,0]
        position, = [i for i,o in enumerate(options,1)
                      if decision==dict(outcome='selected',optionId=o['optionId'])]
        return [issued,frame,position]
    before = ask()
    assert before[-1]==0
    (probe/'drained').touch(exist_ok=False)
    prompt = receive()
    start = frame
    assert prompt['method']=='session/prompt' and type(prompt['id']) is int
    assert prompt['params']==dict(sessionId='fake',prompt=[dict(type='text',text='phase check')])
    during = ask()
    with (probe/'received').open('x') as out: json.dump([before+[start],during+[start]],out)
    send(id=prompt['id'],result=dict(stopReason='cancelled'))

def config():
    return [dict(id='model',currentValue=model,options=[dict(value='other'),dict(value='twin'),dict(value='twin')])]
while True:
    msg = receive()
    method, p = msg['method'], msg['params']
    if checking: setup.append(method)
    if method == 'initialize':
        assert p['protocolVersion'] == 1 and not p['clientCapabilities']
        result = dict(protocolVersion=1)
    elif method == 'session/new':
        assert not p['mcpServers'] and pathlib.Path(p['cwd']).resolve() == pathlib.Path.cwd()
        result = dict(sessionId='fake',configOptions=config(),private='must-not-persist')
        if checking and pathlib.Path.cwd().resolve() != home.resolve():
            result["sessionId"] = "listing"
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
    if checking and method=="session/new" and result["sessionId"]=="listing":
        (probe/"listed").touch(exist_ok=False)
    if checking and method=='session/set_config_option':
        permission_probe()
        break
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

// A reply counts only at the fake ACP peer, not at a dialog or local enqueue.
#[test]
fn permission_receipt() {
    use std::time::Instant;
    let mut rows = Vec::new();
    for local in [false, true] {
        let f = Fixture::new();
        let probe = f.home.path().join("permission-probe");
        fs::create_dir(&probe).unwrap();
        let open = |args: &[&str]| Terminal::run(fake(&f, args).env_remove("LOCAL_KEY"), 24, 98);
        assert!(open(&["login", "antigravity"]).wait_exit().0.success());
        assert!(probe.join("listed").try_exists().unwrap());
        assert_eq!(f.read("antigravity.json"), json!(["other", "twin"]));
        let mut t = open(&[]);
        t.wait("Ask anything");
        t.send("\x1bp");
        t.wait("❯ /model other");
        t.send("twin");
        t.wait("❯ /model twin");
        t.send("\r");
        t.wait("Start Google Antigravity?");
        t.send("\x1b[B\r");
        t.wait("Google manages this chat");
        t.wait("shortcuts");
        let mut choices = HashMap::new();
        let mut answer = |t: &mut Terminal, at: (u64, u64), label: &str, yes: bool| {
            t.wait(&format!("Synthetic {label}"));
            t.wait("Antigravity requests permission");
            t.wait("❯ Deny");
            if label == "violet" {
                // Synchronize on the peer's flushed prompt result, never a delay.
                let until = Instant::now() + Duration::from_secs(5);
                while !probe.join("reported").try_exists().unwrap() {
                    assert!(Instant::now() < until, "missing peer stop result");
                    std::thread::sleep(Duration::from_millis(5));
                }
            }
            if yes {
                t.send("\x1b[B");
                t.wait("❯ Allow once");
            }
            t.send("\r");
            assert!(choices.insert(at, if yes { 2_u64 } else { 1 }).is_none());
        };
        if local {
            t.send("sample five\r");
            answer(&mut t, (1, 1), "silver", true);
            t.wait("Peer recorded silver");
            t.send("\x1b");
            t.wait("Antigravity interrupted");
        } else {
            t.send("sample one\r");
            answer(&mut t, (1, 1), "amber", false);
            t.wait("Peer recorded amber");
            t.wait("shortcuts");
            t.send("sample two\r");
            // The listing-session callback must finish without any key before blue.
            answer(&mut t, (2, 2), "blue", false);
            t.wait("Peer recorded blue");
            t.wait("shortcuts");
            t.send("sample three\r");
            answer(&mut t, (3, 1), "gold", true);
            answer(&mut t, (3, 2), "teal", false);
            t.wait("Peer recorded teal");
            t.wait("shortcuts");
            t.send("sample four\r");
            answer(&mut t, (4, 1), "violet", true);
            t.wait("Antigravity cancelled the turn");
        }
        t.wait("shortcuts");
        t.send("detached sample\r");
        t.wait("Reconnect in /model");
        t.wait("shortcuts");
        t.finish();
        assert!(!f.home.path().join("rpc").try_exists().unwrap());
        assert_eq!(probe.join("reported").try_exists().unwrap(), !local);
        let peer: Vec<[u64; 14]> =
            serde_json::from_slice(&fs::read(probe.join("received")).unwrap()).unwrap();
        for receipt in peer {
            let key = choices
                .remove(&(receipt[0], receipt[1]))
                .unwrap_or_default();
            assert_eq!(receipt[4], u64::from(key != 0));
            let mut row = vec![1 + u64::from(local), key];
            row.extend(receipt);
            rows.push(row);
        }
        assert!(choices.is_empty());
    }
    // Run, key, prompt, slot, request/echo aliases, owned, allow/deny positions,
    // verdict, selection, then prompt/request/reply/close frame and close kind.
    assert_eq!(
        rows,
        [
            vec![1, 1, 1, 1, 1, 1, 1, 2, 3, 1, 3, 7, 8, 9, 11, 1],
            vec![1, 0, 2, 1, 2, 2, 0, 2, 3, 0, 0, 12, 13, 14, 18, 1],
            vec![1, 1, 2, 2, 3, 3, 1, 2, 0, 0, 0, 12, 15, 16, 18, 1],
            vec![1, 2, 3, 1, 4, 4, 1, 3, 1, 2, 3, 19, 20, 21, 25, 1],
            vec![1, 1, 3, 2, 4, 4, 1, 2, 3, 1, 3, 19, 22, 23, 25, 1],
            vec![1, 2, 4, 1, 6, 6, 1, 2, 3, 2, 2, 26, 27, 29, 28, 2],
            vec![2, 2, 1, 1, 1, 1, 1, 2, 3, 2, 2, 7, 8, 9, 11, 3],
        ]
    );
    super::design::observe("permissionReceipt.json", &rows);
}

// Exercise prepare without offering any command that could start an ACP turn.
#[test]
fn permission_phase() {
    let home = tempfile::tempdir().unwrap();
    let root = home.path();
    let probe = root.join("permission-probe");
    fs::create_dir(&probe).unwrap();
    fs::write(probe.join("phase"), []).unwrap();
    fs::write(root.join("login"), []).unwrap();
    fs::write(root.join("antigravity.json"), r#"["other","twin"]"#).unwrap();
    let peer = root.join("agy");
    fs::write(&peer, SERVER).unwrap();
    fs::set_permissions(peer, fs::Permissions::from_mode(0o700)).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_coder"));
    cmd.env_clear()
        .env("PATH", root)
        .env("HOME", root)
        .env("CODER_HOME", root)
        .current_dir(root);
    let mut t = Terminal::run(&mut cmd, 24, 98);
    // Release the command’s duplicate slave handles so finish can observe EOF.
    drop(cmd);
    t.wait("Ask anything");
    t.send("\x1bp");
    t.wait("❯ /model other");
    t.send("twin");
    t.wait("❯ /model twin");
    t.send("\r");
    t.wait("Start Google Antigravity?");
    t.send("\x1b[B\r");
    t.wait("Google manages this chat");
    t.wait("shortcuts");

    // A flushed callback need not yet be pending. Only its parsed reply
    // releases the prompt. Unique echoes pace the driver, not the wire.
    let until = std::time::Instant::now() + Duration::from_secs(6);
    let mut n = 0;
    assert!(!probe.join("drained").try_exists().unwrap());
    loop {
        assert!(std::time::Instant::now() < until, "missing drain reply");
        n += 1;
        let drain = format!("/compact pass{n}.");
        t.send(&format!("{drain}\r"));
        t.wait(&drain);
        t.wait("Command not offered");
        if probe.join("drained").try_exists().unwrap() {
            break;
        }
    }
    t.send("phase check\r");
    t.wait("Synthetic phase");
    t.wait("Antigravity requests permission");
    t.wait("❯ Deny");
    t.send("\x1b[B");
    t.wait("❯ Allow once");
    t.send("\r");
    t.wait("Antigravity cancelled the turn");
    t.wait("shortcuts");
    t.finish();
    assert!(!root.join("rpc").try_exists().unwrap());
    let rows: Vec<Vec<u64>> =
        serde_json::from_slice(&fs::read(probe.join("received")).unwrap()).unwrap();
    // Callback flush, reply read, selected option (zero cancelled), prompt read.
    assert_eq!(rows, [vec![7, 8, 0, 9], vec![10, 11, 2, 9]]);
    super::design::observe("permissionPhase.json", &rows);
}
