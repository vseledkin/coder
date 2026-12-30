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

#[test]
fn handoff_cut() {
    handoff::capture();
}

#[test]
fn return_cut() {
    handoff::capture_return();
}

#[test]
fn busy_pick() {
    handoff::capture_busy();
}

mod handoff {
    use super::*;
    use std::{
        env,
        os::unix::{fs::MetadataExt, process::CommandExt},
        path::Path,
        time::Instant,
    };
    use wait_timeout::ChildExt;

    const LIST: &str = "antigravity.json";
    const LISTING: &str = r#"["other","twin"]"#;
    const CASE: &str = "CODER_TEST_HANDOFF_CUT";
    const ARGS: [&str; 3] = ["--exact", "antigravity::handoff_cut", "--nocapture"];
    const PREFIX: &str = "HANDOFF_ROW:";

    // Wrap the existing SERVER at its dispatch loop. Keep the actual peer's
    // parser, replies and ordinary two-chunk turn. Do not log any raw frame.
    const ENTRY: &str = r#"
probe = home/'cut'
(probe/'opens'/str(len(list((probe/'opens').iterdir())))).mkdir()
assert sys.argv[1:] == ['acp']
"#;
    const PROBE: &str = r#"
import time
probe = home/'cut'
case = int((probe/'case').read_text())
workspace = (home.parent/'work').resolve()
actual = pathlib.Path.cwd().resolve()
issued = None
flags = [0]*11
flags[0] = actual == workspace and actual != home.resolve()
flags[1] = 'LOCAL_KEY' not in os.environ and 'CODER_HOME' not in os.environ
assert flags[0] and flags[1] and not checking
frames = []
original_read, original_send = receive, send

def publish(name):
    assert frame == len(frames)
    tmp = probe/(name+'.tmp')
    with tmp.open('x') as out:
        json.dump([frames,list(map(int,flags))],out)
    tmp.replace(probe/name)

def hold(name):
    gate = probe/(name+'.go')
    assert not gate.exists()
    publish(name)
    deadline = time.monotonic()+8
    while not gate.exists():
        if time.monotonic() >= deadline: raise TimeoutError()
        if hasattr(os,'sched_yield'): os.sched_yield()
    assert gate.read_bytes() == b'go'

def receive():
    try:
        packet = original_read()
    except SystemExit:
        publish('closed')
        raise
    seq, method, params = packet['id'], packet['method'], packet['params']
    assert type(seq) is int and seq == 1 + sum(i in [1,3,5,7] for i in frames)
    assert packet == dict(jsonrpc='2.0',id=seq,method=method,params=params)
    flags[10] |= any(s in json.dumps(packet) for s in ('parked-question','parked-private','parked-answer'))
    if method == 'initialize':
        info = dict(name='coder', version=(probe/'version').read_text())
        assert params == dict(protocolVersion=1,clientCapabilities={},clientInfo=info)
        frames.append(1)
    elif method == 'session/new':
        flags[2] = pathlib.Path(params['cwd']).resolve() == actual == workspace
        flags[3] = params['mcpServers'] == []
        assert flags[2] and flags[3] and set(params) == {'cwd','mcpServers'}
        frames.append(3)
        hold('new')
    elif method == 'session/set_config_option':
        assert issued and params == dict(sessionId=issued,configId='model',value='twin')
        frames.append(5)
        hold('set')
    elif method == 'session/prompt':
        flags[7] = issued is not None and params['sessionId'] == issued
        flags[8] = params == dict(sessionId=issued,prompt=[dict(type='text',text='delegate check')])
        flags[9] += int(not (probe/'voluntary').exists())
        frames.append(7)
        hold('prompt')
        assert flags[7] and flags[8]
    else: raise AssertionError()
    return packet

def send(**packet):
    global model, issued
    if packet.get('method') == 'session/update':
        assert method == 'session/prompt'
        word = 'agent reply ' if frames[-1]==7 else 'twin'
        update = dict(sessionUpdate='agent_message_chunk',content=dict(type='text',text=word))
        assert packet['params']==dict(sessionId=issued,update=update)
        code = 8
    else:
        assert packet['id'] == msg['id']
        result = packet['result']
        if method == 'initialize':
            assert result == dict(protocolVersion=1)
            code = 2
        elif method == 'session/new':
            issued = result['sessionId']
            assert issued and result['private']=='must-not-persist'
            option = result['configOptions'][0]
            if case == 3: option['options'] = [dict(value='other')]
            if case == 7:
                model = 'twin'
                option['currentValue'] = model
            flags[4] = any(o['value']=='twin' for o in option['options'])
            flags[5] = option['currentValue']=='twin'
            code = 4
        elif method == 'session/set_config_option':
            option = result['configOptions'][0]
            if case == 4: option['currentValue'] = 'other'
            flags[6] = option['currentValue']=='twin'
            code = 6
        else:
            assert method == 'session/prompt' and result==dict(stopReason='end_turn')
            code = 9
    original_send(**packet)
    frames.append(code)

publish('entry')
"#;

    fn install(home: &Path, case: u64) {
        let probe = home.join("cut");
        fs::create_dir_all(probe.join("opens")).unwrap();
        fs::write(probe.join("case"), case.to_string()).unwrap();
        fs::write(probe.join("version"), env!("CARGO_PKG_VERSION")).unwrap();
        fs::write(home.join("login"), []).unwrap();
        fs::write(home.join(LIST), LISTING).unwrap();
        let logging = "        with (home/'rpc').open('a') as log: log.write(line)";
        let dispatch = "\nwhile True:\n    msg = receive()";
        assert_eq!(SERVER.matches(logging).count(), 1);
        assert_eq!(SERVER.matches(dispatch).count(), 1);
        let home_line = "home = pathlib.Path.home()";
        assert_eq!(SERVER.matches(home_line).count(), 1);
        let script = SERVER
            .replace(home_line, &format!("{home_line}\n{ENTRY}"))
            .replace(logging, r#"        assert line.endswith('\n')"#)
            .replace(dispatch, &format!("\n{PROBE}{dispatch}"));
        let agy = home.join("agy");
        fs::write(&agy, script).unwrap();
        fs::set_permissions(agy, fs::Permissions::from_mode(0o700)).unwrap();
        // A saved custom list avoids model discovery. Even the base scheme
        // cannot send HTTP. No native or Google credential is configured.
        let mut cfg = json!({"provider":"openai-responses","model":"parked","auth":"none","api_base":"offline://fixture"});
        cfg["connections"] =
            json!({"native":{"name":"Parked","models":["parked"],"config":cfg.clone()}});
        cfg["active_connection"] = json!("native");
        cfg["session_titles"] = json!("off");
        cfg["next_question"] = json!(false);
        cfg["project_instructions"] = json!(false);
        fs::write(home.join("config.json"), cfg.to_string()).unwrap();
    }

    fn terminal(home: &Path, work: &Path, args: &[&str]) -> Terminal {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_coder"));
        cmd.env_clear()
            .current_dir(work)
            .env("HOME", home)
            .env("CODER_HOME", home)
            .env("LOCAL_KEY", "inert-fixture-marker")
            .env("PATH", home)
            .args(args);
        // No duplicate PTY slave handles during finish.
        Terminal::run(&mut cmd, 36, 220)
    }
    fn read(dir: &Path, name: &str) -> Value {
        serde_json::from_slice(&fs::read(dir.join(name)).unwrap()).unwrap()
    }
    fn inode(path: &Path) -> (u64, u64) {
        let m = fs::symlink_metadata(path).unwrap();
        assert!(!m.is_symlink());
        (m.dev(), m.ino())
    }
    fn replace(home: &Path) {
        let file = home.join(LIST);
        let old = inode(&file);
        let tmp = home.join("replacement");
        fs::write(&tmp, LISTING).unwrap();
        fs::rename(tmp, &file).unwrap();
        assert!(inode(&file) != old && fs::read_to_string(file).unwrap() == LISTING);
    }
    fn opens(probe: &Path) -> u64 {
        fs::read_dir(probe.join("opens")).unwrap().count() as u64
    }
    fn marker(probe: &Path, name: &str) {
        let tmp = probe.join("release.tmp");
        let target = probe.join(name);
        assert!(!target.try_exists().unwrap());
        fs::write(&tmp, b"go").unwrap();
        fs::rename(tmp, target).unwrap();
    }

    #[derive(Default, serde::Deserialize)]
    struct Receipt(Vec<u64>, [u64; 11]);
    impl Receipt {
        fn wait(probe: &Path, name: &str) -> Self {
            let file = probe.join(name);
            let deadline = Instant::now() + Duration::from_secs(6);
            while !file.try_exists().unwrap() {
                assert!(Instant::now() < deadline, "missing peer barrier");
                std::thread::yield_now();
            }
            serde_json::from_slice(&fs::read(file).unwrap()).unwrap()
        }
        fn count(&self, kind: u64) -> u64 {
            self.0.iter().filter(|&&k| k == kind).count() as u64
        }
        fn position(&self, kind: u64) -> u64 {
            self.0
                .iter()
                .position(|&k| k == kind)
                .map_or(0, |n| n as u64 + 1)
        }
    }

    #[derive(PartialEq)]
    struct Parked {
        transcript: Value,
        log: Vec<Value>,
        meta: Value,
        messages: Option<Vec<u8>>,
        config: Value,
        info: Value,
        directory: (u64, u64),
    }
    impl Parked {
        fn load(dir: &Path) -> Self {
            let log = fs::read_to_string(dir.join("log/journal.jsonl"))
                .unwrap()
                .lines()
                .map(|s| serde_json::from_str(s).unwrap())
                .collect();
            let path = dir.join("messages.json");
            let messages = path.try_exists().unwrap().then(|| fs::read(path).unwrap());
            Self {
                transcript: read(dir, "transcript.json"),
                log,
                meta: read(dir, ".state/meta.json"),
                messages,
                config: read(dir, "config.json"),
                info: read(dir, "session.json"),
                directory: inode(dir),
            }
        }
        fn edited(&self, history: &Value) -> bool {
            let edits: Vec<_> = self
                .log
                .iter()
                .filter(|e| e["type"] == "context_edit")
                .collect();
            self.transcript == *history
                && self.meta["transcript_edits"] == 1
                && edits.len() == 1
                && edits[0]["items_before"] == 0
                && edits[0]["items_after"] == 3
                && edits[0]["when"] == "between turns"
        }
        fn starts(&self) -> u64 {
            self.log
                .iter()
                .filter(|e| e["type"] == "model_call")
                .count() as u64
        }
    }

    fn show(t: &mut Terminal, work: &Path) -> bool {
        t.send("twin");
        t.wait("❯ /model twin");
        t.send("\r");
        t.wait("Start Google Antigravity?");
        t.wait("Start Antigravity in this folder");
        let s = t.visible();
        s.contains("twin · Google login")
            && s.contains("Only continue in a trusted folder.")
            && s.contains("agy can run tools and workspace hooks under its own rules.")
            && s.contains("No Coder history is sent.")
            && s.contains(&format!("{work:?}"))
            && s.contains("❯ Keep current model")
    }
    fn decision(t: &mut Terminal, case: u64) -> (u64, bool) {
        let cues = [
            "Connection changed.",
            "Antigravity access changed.",
            "did not confirm the selected model",
            "Google manages this chat",
        ];
        let expected = match case {
            0 => 1,
            1 | 2 => 2,
            3 => 3,
            4 => 4,
            _ => 5,
        };
        if expected != 1 {
            t.wait(cues[expected - 2]);
        }
        t.wait_for("? for shortcuts", "Start Google Antigravity?");
        let screen = t.visible();
        let outcome = cues
            .iter()
            .position(|s| screen.contains(*s))
            .map_or(1, |i| i + 2);
        assert_eq!(outcome, expected);
        // A refused *selection* must consume its own input. Check which mode
        // answers a local status command; do not submit another native task.
        t.send("/status\r");
        let delegated = "Coder does not meter this session.";
        let parked = "context edits 1";
        t.wait(if outcome == 5 { delegated } else { parked });
        let screen = t.visible();
        let active = screen.contains(delegated);
        assert_eq!(active, outcome == 5);
        if !active {
            assert!(screen.lines().any(|l| {
                l.split_whitespace()
                    .collect::<Vec<_>>()
                    .windows(2)
                    .any(|w| w == ["Model", "parked"])
            }));
        }
        t.wait("? for shortcuts");
        (outcome as u64, active)
    }

    fn exercise(case: u64) -> Vec<u64> {
        let root = tempfile::tempdir().unwrap();
        let base = root.path().canonicalize().unwrap();
        let home = base.join("home");
        let work = base.join("work");
        fs::create_dir(&home).unwrap();
        fs::create_dir(&work).unwrap();
        install(&home, case);
        let profile = read(&home, "config.json");
        let listing = home.join(LIST);
        let original = inode(&listing);
        let original_listing = fs::read(&listing).unwrap();
        assert!(
            original_listing.as_slice() == LISTING.as_bytes()
                && read(&home, LIST) == json!(["other", "twin"])
        );
        let probe = home.join("cut");
        // Start a real empty session. Reopen the same record after a manual
        // edit; do not synthesize a native success, request log, or charge.
        let mut bootstrap = terminal(&home, &work, &[]);
        bootstrap.wait("Ask anything");
        bootstrap.finish();
        let sessions = home.join("sessions");
        let dir = fs::read_dir(&sessions)
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
            .path();
        let id = dir.file_name().unwrap().to_str().unwrap();
        assert!(read(&dir, "transcript.json")["items"] == json!([]));
        let history = json!({"items":[
            {"type":"message","role":"user","content":[{"type":"input_text","text":"parked-question"}]},
            {"type":"reasoning","encrypted_content":"parked-private"},
            {"type":"message","role":"assistant","content":[{"type":"output_text","text":"parked-answer"}]}
        ]});
        fs::write(dir.join("transcript.json"), history.to_string()).unwrap();
        let mut t = terminal(&home, &work, &["--resume", id]);
        t.wait("Ask anything");
        // Require the loaded native picker and linked listing, not only
        // an initial empty composer frame, before taking the baseline.
        t.send("\x1bp");
        t.wait("/model parked");
        t.wait("/model twin");
        let native = Parked::load(&dir);
        let shown = show(&mut t, &work);
        let edited = native.edited(&history);
        assert!(
            edited
                && shown
                && native.starts() == 0
                && native.meta["model_calls"] == 0
                && native.messages.is_none()
        );
        assert!(
            native.info["id"] == id
                && native.info["cwd"] == work.to_str().unwrap()
                && native.config["model"] == "parked"
                && native.config["auth"] == "none"
                && native.config["connection_id"] == "native"
                && native.config["api_base"] == profile["api_base"]
                && native.meta["transcript_edit_pending"] == true
        );
        let unchanged = || assert!(Parked::load(&dir) == native);
        let start = case != 0;
        let submit = case >= 6;
        if case == 1 {
            replace(&home);
        }
        if start {
            t.send("\x1b[B");
            t.wait_for("❯ Start Antigravity in this folder", "❯ Keep current model");
        }
        let before = opens(&probe) == 0 && !probe.join("entry").try_exists().unwrap();
        let early = inode(&listing) != original;
        assert!(before && early == (case == 1));
        unchanged();
        t.send("\r");
        let mut at_set = 0;
        let mut prefix = Vec::new();
        let mut barrier = |name: &str, expected: &[u64]| {
            let read = Receipt::wait(&probe, name);
            assert!(read.0 == expected && read.0.starts_with(&prefix) && read.1[10] == 0);
            assert!(opens(&probe) == 1 && read.1[..2] == [1, 1]);
            if name != "entry" {
                assert!(read.1[2..4] == [1, 1]);
            }
            if name == "prompt" {
                assert!(read.1[7..10] == [1, 1, 0]);
            }
            unchanged();
            prefix = read.0;
        };
        if case >= 2 {
            barrier("entry", &[]);
            barrier("new", &[1, 2, 3]);
            assert!(inode(&listing) == original);
            marker(&probe, "new.go");
            if matches!(case, 2 | 4 | 5 | 6) {
                // Receipt of set, including the returned session binding,
                // places this cut after a successfully processed session/new.
                barrier("set", &[1, 2, 3, 4, 5]);
                assert!(inode(&listing) == original);
                if case == 2 {
                    replace(&home);
                }
                at_set = if inode(&listing) == original { 1 } else { 2 };
                assert_eq!(at_set, if case == 2 { 2 } else { 1 });
                unchanged();
                marker(&probe, "set.go");
            }
        }
        let (outcome, external) = decision(&mut t, case);
        // A refused open must already have drained. Conversely, a successful
        // launch must still own its child before a prompt or explicit quit.
        assert_eq!(
            probe.join("closed").try_exists().unwrap(),
            matches!(case, 2..=4)
        );
        assert!(!probe.join("prompt").try_exists().unwrap());
        unchanged();
        let mut answer = false;
        if submit {
            marker(&probe, "voluntary");
            t.send("delegate check\r");
            barrier(
                "prompt",
                if case == 7 {
                    &[1, 2, 3, 4, 7]
                } else {
                    &[1, 2, 3, 4, 5, 6, 7]
                },
            );
            marker(&probe, "prompt.go");
            t.wait("agent reply twin");
            answer = t.visible().contains("agent reply twin");
            t.wait_for("? for shortcuts", "esc to interrupt");
        }
        if external {
            assert!(!probe.join("closed").try_exists().unwrap());
        }
        let raw = t.finish();
        assert!(!raw.contains("inert-fixture-marker") && !raw.contains("must-not-persist"));
        let opened = opens(&probe);
        assert_eq!(opened, u64::from(case >= 2));
        let eof = probe.join("closed").try_exists().unwrap();
        assert_eq!(eof, opened == 1);
        let peer = if eof {
            Receipt::wait(&probe, "closed")
        } else {
            Receipt::default()
        };
        let expected: &[u64] = match case {
            0 | 1 => &[],
            3 => &[1, 2, 3, 4],
            2 | 4 | 5 => &[1, 2, 3, 4, 5, 6],
            6 => &[1, 2, 3, 4, 5, 6, 7, 8, 8, 9],
            7 => &[1, 2, 3, 4, 7, 8, 8, 9],
            _ => unreachable!(),
        };
        assert!(peer.0 == expected && peer.0.starts_with(&prefix));
        let [
            actual,
            filtered,
            cwd,
            mcp,
            offered,
            current,
            confirmed,
            owned,
            exact,
            automatic,
            leak,
        ] = peer.1;
        assert_eq!([actual, filtered, cwd, mcp], [opened; 4]);
        assert_eq!(offered, u64::from(case >= 2 && case != 3));
        assert_eq!(current, u64::from(case == 7));
        assert_eq!(confirmed, u64::from(matches!(case, 2 | 5 | 6)));
        assert_eq!([owned, exact], [u64::from(submit); 2]);
        assert!(answer == submit && automatic == 0 && leak == 0);
        let changed = inode(&listing) != original;
        let listed = fs::read(&listing).unwrap() == original_listing
            && read(&home, LIST) == json!(["other", "twin"]);
        let end = Parked::load(&dir);
        let starts = end.starts() - native.starts();
        let settled = end.meta["model_calls"].as_u64().unwrap()
            - native.meta["model_calls"].as_u64().unwrap();
        let parked = end.transcript == native.transcript
            && end.log == native.log
            && end.meta == native.meta
            && end.messages == native.messages;
        let route = end.config == native.config
            && end.info == native.info
            && end.directory == native.directory
            && fs::read_dir(sessions).unwrap().count() == 1;
        let same = read(&home, "config.json") == profile
            && ["auth.json", "models.json", "rpc"]
                .iter()
                .all(|name| !home.join(name).try_exists().unwrap());
        assert!(listed && changed == matches!(case, 1 | 2) && parked && route && same);
        vec![
            case,
            start.into(),
            submit.into(),
            edited.into(),
            shown.into(),
            before.into(),
            early.into(),
            at_set,
            changed.into(),
            listed.into(),
            opened,
            actual,
            filtered,
            peer.count(1),
            peer.count(2),
            peer.count(3),
            cwd,
            mcp,
            peer.position(3),
            peer.position(4),
            offered,
            current,
            peer.count(5),
            peer.position(5),
            peer.position(6),
            confirmed,
            outcome,
            external.into(),
            peer.count(7),
            peer.position(7),
            owned,
            exact,
            peer.count(8),
            peer.position(9),
            answer.into(),
            peer.0.len() as u64,
            eof.into(),
            automatic,
            leak,
            starts,
            settled,
            parked.into(),
            route.into(),
            same.into(),
        ]
    }

    // Contain the PTY helper's possible full-screen diagnostics. A successful
    // zero-test invocation is not evidence: require one numeric packet.
    pub(super) fn capture() {
        if let Some(id) = env::var_os(CASE) {
            assert!(
                env::args_os()
                    .skip(1)
                    .eq(ARGS.map(std::ffi::OsString::from))
            );
            assert!(env::var_os("CODER_TEST_RECEIPTS").is_none());
            let case: u64 = id.to_str().unwrap().parse().unwrap();
            assert!(case < 8);
            let row = exercise(case);
            println!("\n{PREFIX}{}", serde_json::to_string(&row).unwrap());
            return;
        }
        let mut rows = Vec::new();
        for case in 0u64..8 {
            let root = tempfile::tempdir().unwrap();
            let mut worker = Command::new(env::current_exe().unwrap())
                .args(ARGS)
                .env_clear()
                .current_dir(root.path())
                .env("HOME", root.path())
                .env("TMPDIR", root.path())
                .env(CASE, case.to_string())
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .process_group(0)
                .spawn()
                .unwrap();
            let Ok(Some(status)) = worker.wait_timeout(Duration::from_secs(40)) else {
                let _ = worker.kill();
                let _ = worker.wait();
                panic!("handoff cut {case} stalled");
            };
            assert!(status.success(), "handoff cut {case} failed");
            let out = worker.wait_with_output().unwrap();
            let mut packets = std::str::from_utf8(&out.stdout)
                .unwrap()
                .lines()
                .filter_map(|l| l.strip_prefix(PREFIX));
            let row: Vec<u64> =
                serde_json::from_str(packets.next().expect("missing handoff packet")).unwrap();
            assert!(row.len() == 44 && row[0] == case && packets.next().is_none());
            rows.push(row);
        }
        receipts::observe("handoffCut.json", &rows);
    }

    pub(super) fn capture_busy() {
        busy::capture();
    }

    mod busy {
        use super::*;
        use std::io::Read;

        const ROLE: &str = "CODER_TEST_BUSY_PICK";
        const RUN: [&str; 3] = ["--exact", "antigravity::busy_pick", "--nocapture"];
        const PACKET: &str = "BUSY_ROW:";
        const SETUP: &[u64] = &[1, 2, 3, 4, 5, 6];
        const TWIN: &[u64] = &[1, 2, 3, 4, 5, 6, 7, 8, 8, 9];
        const ALIAS: &[u64] = &[1, 2, 3, 4, 5, 6, 10, 11, 7, 8, 8, 9];
        const REOPEN: &str = "Reopen /model";
        const EXTERNAL: &str = "Coder does not meter this session.";
        const LOCK: &str = ".state/session.lock";

        // Keep SERVER's ordinary dispatch and live model selection. The peer
        // MUST accept m. Rejecting it, or returning the old model, would hide
        // the very switch this regression is meant to catch. Use the handoff
        // probe's numeric publisher, holds, environment and frame counter.
        const EXCHANGE: &str = r#"
def receive():
    try:
        packet = original_read()
    except SystemExit:
        publish('closed')
        raise
    seq, method, p = packet['id'], packet['method'], packet['params']
    assert type(seq) is int and seq == 1 + sum(k in [1,3,5,7,10] for k in frames)
    assert packet == dict(jsonrpc='2.0',id=seq,method=method,params=p)
    if method == 'initialize':
        info = dict(name='coder',version=(probe/'version').read_text())
        assert p==dict(protocolVersion=1,clientCapabilities={},clientInfo=info)
        frames.append(1)
    elif method == 'session/new':
        flags[2] = pathlib.Path(p['cwd']).resolve()==actual==workspace
        flags[3] = p['mcpServers']==[]
        assert flags[2] and flags[3] and set(p)=={'cwd','mcpServers'}
        frames.append(3)
        hold('new')
    elif method == 'session/set_config_option':
        value=p['value']
        assert issued and p==dict(sessionId=issued,configId='model',value=value)
        if value=='twin':
            frames.append(5)
            hold('set')
        else:
            assert value=='m'
            frames.append(10)
            publish('alias')
    elif method == 'session/prompt':
        flags[7] = issued and p['sessionId']==issued
        flags[8] = p==dict(sessionId=issued,prompt=[dict(type='text',text='delegate check')])
        flags[9] = (probe/'voluntary').is_file()
        flags[10] = {'twin':1,'m':2}[model]
        frames.append(7)
        hold('prompt')
        assert flags[7] and flags[8] and flags[9]
    else: raise AssertionError()
    return packet

def send(**packet):
    global issued
    if packet.get('method')=='session/update':
        assert method=='session/prompt'
        text='agent reply ' if frames[-1]==7 else model
        update=dict(sessionUpdate='agent_message_chunk',content=dict(type='text',text=text))
        assert packet['params']==dict(sessionId=issued,update=update)
        code=8
    else:
        assert packet['id']==msg['id']
        result=packet['result']
        if method=='initialize':
            assert result==dict(protocolVersion=1)
            code=2
        elif method=='session/new':
            issued=result['sessionId']
            option=result['configOptions'][0]
            assert issued and option['currentValue']=='other'
            offered=[o['value'] for o in option['options']]
            flags[4]='twin' in offered
            flags[5]='m' in offered
            code=4
        elif method=='session/set_config_option':
            current=result['configOptions'][0]['currentValue']
            assert current==msg['params']['value']==model
            flags[6]={'twin':1,'m':2}[current]
            code=6 if current=='twin' else 11
        else:
            assert method=='session/prompt' and result==dict(stopReason='end_turn')
            code=9
    original_send(**packet)
    frames.append(code)
    name={6:'active',11:'selected',9:'end'}.get(code)
    if name: publish(name)

publish('entry')
"#;

        fn configure(home: &Path) -> Value {
            install(home, 6);
            let mut config = read(home, "config.json");
            config["connections"]["native"]["models"] = json!(["parked", "m"]);
            fs::write(home.join("config.json"), config.to_string()).unwrap();
            fs::write(home.join(LIST), r#"["other","twin","m"]"#).unwrap();
            let path = home.join("agy");
            let source = fs::read_to_string(&path).unwrap();
            let (helpers, _) = PROBE.split_once("def receive():").unwrap();
            let dup = "dict(value='twin'),dict(value='twin')";
            assert_eq!(source.matches(PROBE).count(), 1);
            assert_eq!(source.matches(dup).count(), 1);
            let script = source
                .replace(PROBE, &format!("{helpers}{EXCHANGE}"))
                .replace(dup, "dict(value='twin'),dict(value='m')");
            fs::write(path, script).unwrap();
            config
        }

        fn exists(probe: &Path, name: &str) -> bool {
            probe.join(name).try_exists().unwrap()
        }

        fn chat(home: &Path) -> std::path::PathBuf {
            let mut dirs = fs::read_dir(home.join("sessions")).unwrap();
            let path = dirs.next().unwrap().unwrap().path();
            assert!(dirs.next().is_none());
            path
        }

        fn start(t: &mut Terminal, work: &Path, probe: &Path) -> Receipt {
            t.wait("Ask anything");
            t.send("\x1bp");
            t.wait("/model parked");
            t.wait("/model twin");
            assert!(show(t, work));
            assert_eq!(opens(probe), 0);
            t.send("\x1b[B");
            t.wait_for("❯ Start Antigravity in this folder", "❯ Keep current model");
            t.send("\r");
            for (gate, n) in [("new", 3), ("set", 5)] {
                let r = Receipt::wait(probe, gate);
                assert!(r.0 == SETUP[..n] && r.1[..4] == [1; 4]);
                marker(probe, &format!("{gate}.go"));
            }
            let active = Receipt::wait(probe, "active");
            t.wait("Google manages this chat");
            t.wait("twin · Antigravity");
            t.wait("? for shortcuts");
            assert!(active.0 == SETUP && active.1[..7] == [1; 7] && opens(probe) == 1);
            active
        }

        fn command(home: &Path, role: &str) -> Command {
            let mut cmd = Command::new(env::current_exe().unwrap());
            cmd.args(RUN)
                .current_dir(home)
                .env_clear()
                .env("HOME", home)
                .env("TMPDIR", home)
                .env(ROLE, role)
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null());
            cmd
        }

        fn same_file(path: &Path, file: &fs::File) -> bool {
            let m = file.metadata().unwrap();
            m.is_file() && inode(path) == (m.dev(), m.ino())
        }

        fn blocked(file: &fs::File) -> bool {
            match file.try_lock() {
                Ok(()) => {
                    file.unlock().unwrap();
                    false
                }
                Err(fs::TryLockError::WouldBlock) => true,
                Err(fs::TryLockError::Error(_)) => panic!("lock probe failed"),
            }
        }

        // A distinct process with its own open file description holds the
        // exact existing lock until the PTY driver explicitly releases it.
        fn hold() {
            let home = env::current_dir().unwrap();
            let probe = home.join("cut");
            let path = chat(&home).join(LOCK);
            let file = fs::File::open(&path).unwrap();
            file.lock().unwrap();
            assert!(same_file(&path, &file));
            marker(&probe, "holding");
            let mut release = [0u8; 1];
            std::io::stdin().read_exact(&mut release).unwrap();
            assert!(release == [1] && same_file(&path, &file));
            file.unlock().unwrap();
            marker(&probe, "released");
        }

        struct Holder(Child);
        impl Holder {
            fn acquire(home: &Path, probe: &Path) -> Self {
                let mut child = Self(command(home, "hold").stdin(Stdio::piped()).spawn().unwrap());
                let deadline = Instant::now() + Duration::from_secs(6);
                while !exists(probe, "holding") {
                    assert!(
                        Instant::now() < deadline && child.live(),
                        "missing lock holder"
                    );
                    std::thread::yield_now();
                }
                child
            }
            fn live(&mut self) -> bool {
                self.0.try_wait().unwrap().is_none()
            }
            fn release(mut self, probe: &Path) -> bool {
                self.0.stdin.take().unwrap().write_all(&[1]).unwrap();
                self.0
                    .wait_timeout(Duration::from_secs(6))
                    .unwrap()
                    .is_some_and(|s| s.success())
                    && exists(probe, "released")
            }
        }
        impl Drop for Holder {
            fn drop(&mut self) {
                let _ = self.0.kill();
                let _ = self.0.wait();
            }
        }

        fn composer(view: &str) -> u64 {
            // All three fixture drafts are single-line. Use only the input
            // between the two horizontal rules, never the echoed user row.
            let lines: Vec<_> = view.lines().collect();
            let Some(frame) = lines.windows(3).rev().find(|rows| {
                rows[0].starts_with("────")
                    && rows[2].starts_with("────")
                    && rows[1].starts_with("› ")
            }) else {
                return 0;
            };
            match frame[1].strip_prefix("› ").map(str::trim_end) {
                Some("Ask anything · / commands · @ files") => 1,
                Some("delegate check") => 2,
                Some("/model m") => 3,
                _ => 0,
            }
        }

        // Count only menu rows; the query and any command echo can also
        // contain the same text. Never use rendered text as input.
        fn rows(view: &str) -> (u64, bool, bool) {
            let mut count = 0;
            let mut native = false;
            let mut google = false;
            for line in view.lines().map(str::trim_start) {
                let row = line.strip_prefix("❯ ").unwrap_or(line);
                if !row.starts_with("/model m ") {
                    continue;
                }
                count += 1;
                native |= line.starts_with("❯ ") && row.contains("No API key · Parked");
                google |= row.contains("Google login · Antigravity");
            }
            (count, native, google)
        }

        fn pick(t: &mut Terminal) -> (u64, bool, bool) {
            t.send("\x1bp");
            t.wait("/model twin");
            t.wait("/model parked");
            t.send("m");
            let view = t.wait_reclaim_frame(|v| {
                composer(v) == 3 && rows(v) == (2, true, true) && !v.contains("/model twin")
            });
            rows(&view)
        }

        fn retry(view: &str) -> bool {
            view.contains("Session already in use") && view.contains("submit again.")
        }

        fn rejection(t: &mut Terminal) -> String {
            t.wait_reclaim_frame(|v| {
                let state = composer(v);
                // A flash may occupy the shortcut footer. Require a visible
                // notice and composer together, not an elapsed quiet period.
                !v.contains("❯ /model")
                    && ((v.contains(REOPEN) && state != 0) || (retry(v) && matches!(state, 2 | 3)))
            })
        }

        fn quiet(probe: &Path) -> bool {
            opens(probe) == 1
                && ["alias", "selected", "prompt", "end", "closed"]
                    .iter()
                    .all(|name| !exists(probe, name))
        }

        fn status(t: &mut Terminal, probe: &Path) -> (u64, u64, u64) {
            assert!(!t.visible().contains(EXTERNAL));
            t.send("/status\r");
            t.wait(EXTERNAL);
            t.wait("? for shortcuts");
            let s = t.visible();
            let model = match (
                s.contains("Google login · twin. /model changes"),
                s.contains("Google login · m. /model changes"),
            ) {
                (true, false) => 1,
                (false, true) => 2,
                _ => panic!("ambiguous active model"),
            };
            let alias = if exists(probe, "alias") {
                Receipt::wait(probe, "alias").count(10)
            } else {
                0
            };
            let prompts = if exists(probe, "prompt") {
                Receipt::wait(probe, "prompt").count(7)
            } else {
                0
            };
            assert_eq!(alias, u64::from(model == 2));
            (model, alias, prompts)
        }

        fn ordinary(t: &mut Terminal, probe: &Path, lock: &fs::File) -> (u64, bool, bool, u64) {
            let received = Receipt::wait(probe, "prompt");
            let f = received.1;
            let bound = f[7..10] == [1, 1, 1] && f[6] == f[10] && received.count(7) == 1;
            let busy = blocked(lock);
            assert!(busy && bound);
            marker(probe, "prompt.go");
            let done = Receipt::wait(probe, "end");
            assert!(done.0.starts_with(&received.0) && done.count(9) == 1);
            let s = t.wait_reclaim_frame(|v| {
                v.contains("? for shortcuts")
                    && (v.contains("agent reply twin") || v.contains("agent reply m"))
            });
            let reply = match (s.contains("agent reply twin"), s.contains("agent reply m")) {
                (true, false) => 1,
                (false, true) => 2,
                _ => panic!("ambiguous peer reply"),
            };
            assert_eq!(reply, f[10]);
            (f[10], bound, busy, reply)
        }

        fn fresh(t: &mut Terminal, probe: &Path) -> (u64, bool, bool, u64, bool) {
            assert!(!exists(probe, "closed"));
            let (n, focused, duplicate) = pick(t);
            t.send("\r");
            t.wait("Leave Antigravity?");
            t.wait("Return to Coder");
            let screen = t.visible();
            let leave =
                screen.contains("❯ Keep Antigravity") && screen.contains("without importing them?");
            assert!(leave && !exists(probe, "closed"));
            t.send("\x1b[B");
            t.wait_for("❯ Return to Coder", "❯ Keep Antigravity");
            t.send("\r");
            t.wait_for("m · high", "Leave Antigravity?");
            t.wait("? for shortcuts");
            t.send("/status\r");
            t.wait("model calls 0 · tool calls 0 · context edits 0");
            let view = t.visible();
            let native = view.lines().any(|line| {
                line.split_whitespace()
                    .collect::<Vec<_>>()
                    .windows(6)
                    .any(|w| w == ["Model", "m", "·", "high", "·", "openai-responses"])
            });
            let returned = if native && !view.contains(EXTERNAL) {
                3
            } else {
                0
            };
            let eof = exists(probe, "closed");
            assert!(returned == 3 && eof);
            (n, focused && duplicate, leave, returned, eof)
        }

        fn exercise(case: u64) -> Vec<u64> {
            let busy = case != 2;
            let picker = case == 0;
            let root = tempfile::tempdir().unwrap();
            let base = root.path().canonicalize().unwrap();
            let home = base.join("home");
            let work = base.join("work");
            let probe = home.join("cut");
            fs::create_dir(&home).unwrap();
            fs::create_dir(&work).unwrap();
            let profile = configure(&home);
            let config = home.join("config.json");
            let listing = home.join(LIST);
            let mut t = terminal(&home, &work, &[]);
            let active = start(&mut t, &work, &probe);
            let dir = chat(&home);
            let path = dir.join(LOCK);
            let lock = fs::File::open(&path).unwrap();
            let chat_file = dir.join("config.json");
            let revision = (inode(&config), inode(&chat_file), inode(&listing));
            let baseline = Parked::load(&dir);
            assert!(
                same_file(&path, &lock)
                    && baseline.starts() == 0
                    && baseline.meta["model_calls"] == 0
                    && baseline.transcript["items"] == json!([])
                    && baseline.messages.is_none()
                    && baseline.config["model"] == "parked"
                    && baseline.config["connection_id"] == "native"
                    && baseline.info["cwd"] == work.to_str().unwrap()
                    && baseline.meta["session_id"].is_string()
            );
            let parked = || {
                Parked::load(&dir) == baseline
                    && read(&home, "config.json") == profile
                    && revision == (inode(&config), inode(&chat_file), inode(&listing))
            };
            let (duplicates, focus, other) = if picker {
                pick(&mut t)
            } else {
                if busy {
                    t.send("delegate check");
                    t.wait_reclaim_frame(|v| composer(v) == 2);
                } else {
                    // Deliberately typed command, no selected destination.
                    t.send("/model m");
                    t.wait_reclaim_frame(|v| composer(v) == 3 && rows(v).0 == 2);
                    t.send("\x1b");
                    t.wait_reclaim_frame(|v| composer(v) == 3 && rows(v).0 == 0);
                }
                (0, false, false)
            };
            assert!(quiet(&probe) && parked() && !t.visible().contains(REOPEN));
            let mut holder = busy.then(|| Holder::acquire(&home, &probe));
            let ready = holder.as_mut().is_some_and(Holder::live);
            let conflict = busy && same_file(&path, &lock) && blocked(&lock);
            assert!(ready == busy && conflict == busy);
            t.send("\r");
            let mut reopen = false;
            let mut ordinary_retry = false;
            let mut restored = 0;
            let mut held = false;
            let mut no_leave = false;
            let mut held_quiet = false;
            let mut joined = false;
            let mut free = false;
            let mut second = false;
            if let Some(mut holder) = holder {
                let rejected = rejection(&mut t);
                reopen = rejected.contains(REOPEN);
                ordinary_retry = retry(&rejected);
                restored = composer(&rejected);
                held = holder.live() && same_file(&path, &lock) && blocked(&lock);
                no_leave = !rejected.contains("Leave Antigravity?");
                held_quiet = quiet(&probe) && parked();
                assert!(held && no_leave && held_quiet && !exists(&probe, "released"));
                joined = holder.release(&probe);
                free = same_file(&path, &lock) && !blocked(&lock);
                assert!(joined && free && quiet(&probe) && parked());
                if !picker {
                    marker(&probe, "voluntary");
                }
                // This is the entire retry, even on the old text-only path.
                t.send("\r");
                second = true;
            }
            if !busy || restored == 3 {
                // Drain a real model change before asking status. Do not let a
                // failed notice check mask the unsafe path on the old host.
                let request = Receipt::wait(&probe, "alias");
                let selected = Receipt::wait(&probe, "selected");
                assert!(request.0 == ALIAS[..7] && request.1[6] == 1);
                assert!(selected.0 == ALIAS[..8] && selected.1[6] == 2);
                t.wait("m · Antigravity");
                t.wait("? for shortcuts");
            }
            let (controller, turn) = if case == 1 {
                let turn = ordinary(&mut t, &probe, &lock);
                (status(&mut t, &probe), turn)
            } else {
                let state = status(&mut t, &probe);
                assert!(!exists(&probe, "prompt"));
                marker(&probe, "voluntary");
                t.send("delegate check\r");
                (state, ordinary(&mut t, &probe, &lock))
            };
            let (model, at_status, prior) = controller;
            let (at_prompt, bound, prompt_busy, reply) = turn;
            assert_eq!(prior, u64::from(case == 1));
            assert_eq!(model, at_prompt);
            let unchanged = parked();
            assert!(unchanged);
            let (fresh_rows, fresh_focus, leave, returned, early) = fresh(&mut t, &probe);
            let drained = fs::read(probe.join("closed")).unwrap();
            let raw = t.finish();
            assert!(!raw.contains("must-not-persist") && !raw.contains("inert-fixture-marker"));
            let peer = Receipt::wait(&probe, "closed");
            let count = opens(&probe);
            let exact = peer.0 == (if model == 1 { TWIN } else { ALIAS })
                && peer.1[..6] == [1; 6]
                && peer.1[6] == model
                && peer.1[7..10] == [1; 3]
                && peer.1[10] == at_prompt
                && peer.count(10) == at_status
                && peer.count(11) == at_status
                && fs::read(probe.join("closed")).unwrap() == drained;
            let end = Parked::load(&dir);
            let starts = end.starts() - baseline.starts();
            let settled = end.meta["model_calls"].as_u64().unwrap()
                - baseline.meta["model_calls"].as_u64().unwrap();
            let history = end.transcript == baseline.transcript
                && end.messages == baseline.messages
                && end.log == baseline.log
                && !end.log.iter().any(|r| r["type"] == "usage");
            let same = same_file(&path, &lock)
                && !blocked(&lock)
                && end.directory == baseline.directory
                && end.info["id"] == baseline.info["id"]
                && end.info["cwd"] == baseline.info["cwd"]
                && end.meta["session_id"] == baseline.meta["session_id"]
                && [
                    "connection_id",
                    "provider",
                    "api_base",
                    "auth",
                    "gateway",
                    "api_key_env",
                ]
                .iter()
                .all(|&k| end.config[k] == baseline.config[k]);
            let mut expected = profile.clone();
            expected["model"] = json!("m");
            expected["connections"]["native"]["config"]["model"] = json!("m");
            let saved = end.config["model"] == "m"
                && read(&home, "config.json") == expected
                && inode(&config) != revision.0
                && inode(&chat_file) != revision.1;
            let clean = count == 1
                && chat(&home) == dir
                && inode(&listing) == revision.2
                && read(&home, LIST) == json!(["other", "twin", "m"])
                && ["auth.json", "models.json", "rpc"]
                    .iter()
                    .all(|n| !exists(&home, n));
            assert!(exact && starts == 0 && settled == 0 && history && same && saved && clean);
            vec![
                case,
                busy.into(),
                picker.into(),
                active.1[6],
                active.1[5],
                duplicates,
                focus.into(),
                other.into(),
                ready.into(),
                conflict.into(),
                reopen.into(),
                ordinary_retry.into(),
                restored,
                held.into(),
                no_leave.into(),
                held_quiet.into(),
                joined.into(),
                free.into(),
                second.into(),
                model,
                at_status,
                prior,
                at_prompt,
                bound.into(),
                prompt_busy.into(),
                reply,
                unchanged.into(),
                fresh_rows,
                fresh_focus.into(),
                leave.into(),
                returned,
                early.into(),
                count,
                peer.count(3),
                peer.count(5),
                peer.count(10),
                peer.position(10),
                peer.position(7),
                peer.count(7),
                peer.count(9),
                peer.0.len() as u64,
                exact.into(),
                starts,
                settled,
                history.into(),
                same.into(),
                saved.into(),
                clean.into(),
            ]
        }

        pub(super) fn capture() {
            if let Some(role) = env::var_os(ROLE) {
                assert!(
                    env::args_os().skip(1).eq(RUN.map(std::ffi::OsString::from))
                        && env::var_os("CODER_TEST_RECEIPTS").is_none()
                );
                if role == "hold" {
                    return hold();
                }
                let case: u64 = role.to_str().unwrap().parse().unwrap();
                assert!(case < 3);
                let row = exercise(case);
                println!("\n{PACKET}{}", serde_json::to_string(&row).unwrap());
                return;
            }
            let mut rows = Vec::new();
            for case in 0u64..3 {
                let tmp = tempfile::tempdir().unwrap();
                let mut child = command(tmp.path(), &case.to_string())
                    .process_group(0)
                    .stdout(Stdio::piped())
                    .spawn()
                    .unwrap();
                let Ok(Some(status)) = child.wait_timeout(Duration::from_secs(45)) else {
                    let _ = child.kill();
                    let _ = child.wait();
                    panic!("busy pick {case} timeout");
                };
                assert!(status.success(), "busy pick {case} failed");
                let out = child.wait_with_output().unwrap();
                let mut packets = std::str::from_utf8(&out.stdout)
                    .unwrap()
                    .lines()
                    .filter_map(|s| s.strip_prefix(PACKET));
                let row: Vec<u64> =
                    serde_json::from_str(packets.next().expect("missing busy row")).unwrap();
                assert!(row.len() == 48 && row[0] == case && packets.next().is_none());
                rows.push(row);
            }
            // Assert policy only after the peer has actually drained and the
            // recovery path and positive controls have completed. No receipt
            // is published on a misrouted retry.
            let [picked, draft, raw] = rows.as_slice() else {
                unreachable!()
            };
            assert_eq!(
                (
                    draft[10], draft[11], draft[12], draft[19], draft[35], draft[38]
                ),
                (0, 1, 2, 1, 0, 1)
            );
            assert_eq!((raw[19], raw[35], raw[36], raw[37]), (2, 1, 7, 9));
            assert_eq!(
                (
                    picked[10], picked[12], picked[19], picked[35], picked[36], picked[37]
                ),
                (1, 1, 1, 0, 0, 7),
                "picker retry: reopen, composer, active, m requests, m position, prompt position"
            );
            receipts::observe("busyPick.json", &rows);
        }
    }

    pub(super) fn capture_return() {
        returning::run();
    }

    // Each decision starts on a fresh healthy handoff. Never infer a return
    // from historical PTY bytes or from the final saved model alone.
    mod returning {
        use super::*;
        const OLD: &str = "native amber";
        const EDIT: &str = "parked-answer";
        const PRIVATE: &str = "parked-private";
        const NEW: &str = "agent reply twin";
        const AGAIN: &str = "agent encore twin";
        const ONE: &[u64] = &[1, 2, 3, 4, 5, 6, 7, 8, 8, 9];
        const TWO: &[u64] = &[1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 7, 8, 8, 9];
        const ROW_STALE: &str = "Connection changed. Reopen /model and select the model again.";
        const ACTIVE_STALE: &str = "Connection changed. Select a model again.";
        const DELEGATED: &str = "Coder does not meter this session.";
        const CALLS: &str = "model calls 0 · tool calls 0 · context edits 1";

        fn configure(home: &Path) -> Value {
            install(home, 6);
            let mut cfg = read(home, "config.json");
            cfg["connections"]["native"]["models"] = json!(["parked", "cobalt"]);
            fs::write(home.join("config.json"), cfg.to_string()).unwrap();
            // Extend only this run's peer. Keep the ordinary dispatch and
            // publish the first and optional second result only after flush.
            let path = home.join("agy");
            let mut peer = fs::read_to_string(&path).unwrap();
            for (from, to) in [
                (
                    "'parked-private','parked-answer'",
                    "'parked-private','parked-answer','native amber'",
                ),
                (
                    "text='delegate check'",
                    "text=('delegate check' if frames.count(7)==0 else 'delegate again')",
                ),
                (
                    "(probe/'voluntary').exists()",
                    "(probe/('voluntary' if frames.count(7)==0 else 'follow')).exists()",
                ),
                (
                    "hold('prompt')",
                    "assert frames.count(7) <= 2\n        hold('prompt' if frames.count(7)==1 else 'again')",
                ),
                (
                    "update('agent reply ')",
                    "update('agent encore ' if text=='delegate again' else 'agent reply ')",
                ),
                (
                    "word = 'agent reply ' if",
                    "word = ('agent reply ' if frames.count(7)==1 else 'agent encore ') if",
                ),
                (
                    "frames.append(code)",
                    "frames.append(code)\n    if code==9: publish('first' if frames.count(7)==1 else 'second')",
                ),
            ] {
                assert_eq!(peer.matches(from).count(), 1);
                peer = peer.replace(from, to);
            }
            fs::write(path, peer).unwrap();
            cfg
        }

        fn seed(dir: &Path) -> (Value, [Value; 2]) {
            assert!(read(dir, "transcript.json")["items"] == json!([]));
            let edited = json!({"items":[
                {"type":"message","role":"user","content":[{"type":"input_text","text":"parked-question"}]},
                {"type":"reasoning","encrypted_content":PRIVATE},
                {"type":"message","role":"assistant","content":[{"type":"output_text","text":EDIT}]}
            ]});
            // Synthetic replay input, not an observed provider completion.
            // The journal's old public reply is NOT the edited context item.
            let input = [
                json!({"kind":"user","text":"parked-question"}),
                json!({"kind":"assistant","text":OLD}),
            ];
            let mut log = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(dir.join("log/journal.jsonl"))
                .unwrap();
            for row in &input {
                writeln!(log, "{row}").unwrap();
            }
            drop(log);
            fs::write(dir.join("transcript.json"), edited.to_string()).unwrap();
            (edited, input)
        }

        // Ctrl-F computes occurrences over the current conversation rows,
        // excluding its composer. Enter a fresh empty search each time.
        fn hits(t: &mut Terminal, needle: &str, present: bool) -> u64 {
            t.send("\x06");
            t.wait("type to search · enter/n older");
            t.send(needle);
            t.wait(&format!("search: {needle}"));
            t.wait(if present {
                "1 of 1 · enter/n older"
            } else {
                "no match · enter/n older"
            });
            let screen = t.visible();
            assert!(screen.contains(&format!("search: {needle}")));
            let mut footers = screen
                .lines()
                .filter_map(|l| l.split_once(" · enter/n older").map(|(left, _)| left));
            let left = footers.next().expect("missing search footer");
            assert!(footers.next().is_none());
            let count = if left.ends_with("no match") {
                0
            } else {
                left.rsplit_once(" of ").unwrap().1.parse::<u64>().unwrap()
            };
            assert_eq!(count, u64::from(present));
            t.send("\x03");
            t.wait_for("? for shortcuts", "enter/n older");
            count
        }

        fn model(v: &Value) -> u64 {
            match v.as_str() {
                Some("parked") => 1,
                Some("cobalt") => 2,
                _ => panic!("unexpected native preference"),
            }
        }

        fn names(chat: &Parked, home: &Value) -> [u64; 3] {
            [
                model(&chat.config["model"]),
                model(&home["model"]),
                model(&home["connections"]["native"]["config"]["model"]),
            ]
        }

        fn status(t: &mut Terminal, external: bool) -> u64 {
            let before = t.visible();
            assert!(!before.contains(DELEGATED) && !before.contains(CALLS));
            t.send("/status\r");
            t.wait(if external { DELEGATED } else { CALLS });
            t.wait("? for shortcuts");
            let screen = t.visible();
            if screen.contains(DELEGATED) {
                assert!(
                    screen.contains("Antigravity · Google login · twin.")
                        && !screen.contains(CALLS)
                );
                return 3;
            }
            assert!(screen.contains(CALLS));
            let mut choices = screen.lines().filter_map(|line| {
                let mut words = line.split_whitespace();
                words.find(|&w| w == "Model")?;
                words.next()
            });
            let code = model(&json!(choices.next().unwrap()));
            assert!(choices.next().is_none());
            code
        }

        fn file(probe: &Path, name: &str) -> bool {
            probe.join(name).try_exists().unwrap()
        }

        fn sample(probe: &Path, name: &str, frames: &[u64]) -> Receipt {
            let r = Receipt::wait(probe, name);
            assert!(r.0 == frames && r.1[10] == 0 && r.1[9] == 0 && opens(probe) == 1);
            r
        }

        fn prompt(
            t: &mut Terminal,
            probe: &Path,
            dir: &Path,
            work: &Path,
            baseline: &Parked,
        ) -> (bool, bool) {
            t.send("\x1bp");
            t.wait("/model parked");
            t.wait("/model cobalt");
            t.wait("/model twin");
            assert!(show(t, work));
            assert_eq!(opens(probe), 0);
            t.send("\x1b[B");
            t.wait_for("❯ Start Antigravity in this folder", "❯ Keep current model");
            t.send("\r");
            let new = sample(probe, "new", &ONE[..3]);
            assert!(Parked::load(dir) == *baseline);
            marker(probe, "new.go");
            let set = sample(probe, "set", &ONE[..5]);
            assert!(Parked::load(dir) == *baseline);
            marker(probe, "set.go");
            t.wait("Google manages this chat");
            t.wait("? for shortcuts");
            assert!(!file(probe, "prompt"));
            marker(probe, "voluntary");
            t.send("delegate check\r");
            let call = sample(probe, "prompt", &ONE[..7]);
            let bound = new.1[..4] == [1; 4] && set.1[4..6] == [1, 0] && call.1[6] == 1;
            assert!(bound && call.1[7..9] == [1, 1] && Parked::load(dir) == *baseline);
            marker(probe, "prompt.go");
            let end = sample(probe, "first", ONE);
            t.wait(NEW);
            t.wait_for("? for shortcuts", "esc to interrupt");
            let first =
                end.1 == call.1 && end.count(7) == 1 && end.count(8) == 2 && end.count(9) == 1;
            assert!(first && !file(probe, "closed") && Parked::load(dir) == *baseline);
            (bound, first)
        }

        fn invalidate(home: &Path, bytes: &[u8]) {
            let tmp = home.join("replacement");
            let path = home.join("config.json");
            let old = inode(&path);
            fs::write(&tmp, bytes).unwrap();
            fs::rename(tmp, &path).unwrap();
            assert!(old != inode(&path));
        }

        fn choose(t: &mut Terminal, target: &str) -> (u64, bool) {
            t.send("\x1bp");
            t.wait("/model cobalt");
            t.wait("/model parked");
            t.wait("/model twin");
            t.send(target);
            t.wait_for(&format!("❯ /model {target}"), "/model twin");
            let view = t.visible();
            let picked = match (
                view.contains("❯ /model parked"),
                view.contains("❯ /model cobalt"),
            ) {
                (true, false) => 1,
                (false, true) => 2,
                _ => panic!("ambiguous native pick"),
            };
            t.send("\r");
            t.wait("Leave Antigravity?");
            t.wait("Return to Coder");
            let view = t.visible();
            let warning = view.contains(concat!(
                "Its messages stay with Google. ",
                "Resume the parked Coder conversation without importing them?"
            )) && view.contains("❯ Keep Antigravity")
                && view.contains("Return to Coder");
            assert!(warning);
            (picked, warning)
        }

        fn answer(t: &mut Terminal, target: &str, leave: bool, stale: bool) -> u64 {
            t.send("\r");
            let notice = format!("{target} · high");
            if leave {
                if stale {
                    t.wait(ROW_STALE);
                } else {
                    t.wait(OLD);
                    t.wait(&notice);
                }
            }
            t.wait_for("? for shortcuts", "Leave Antigravity?");
            let screen = t.visible();
            let outcome = if screen.contains(ROW_STALE) {
                3
            } else if screen.contains(OLD) && screen.contains(&notice) {
                2
            } else {
                1
            };
            assert_eq!(
                outcome,
                if !leave {
                    1
                } else if stale {
                    3
                } else {
                    2
                }
            );
            outcome
        }

        fn follow(t: &mut Terminal, probe: &Path, stale: bool) -> u64 {
            assert!(
                !file(probe, "closed")
                    && !file(probe, "again")
                    && !t.visible().contains(ACTIVE_STALE)
            );
            marker(probe, "follow");
            t.send("delegate again\r");
            if stale {
                t.wait(ACTIVE_STALE);
            } else {
                let r = sample(probe, "again", &TWO[..11]);
                assert!(r.1[7..9] == [1, 1]);
                marker(probe, "again.go");
                sample(probe, "second", TWO);
                t.wait(AGAIN);
            }
            t.wait_for("? for shortcuts", "esc to interrupt");
            let screen = t.visible();
            match (screen.contains(AGAIN), screen.contains(ACTIVE_STALE)) {
                (true, false) => 1,
                (false, true) => 2,
                _ => panic!("ambiguous delegated challenge"),
            }
        }

        fn identity(before: &Parked, after: &Parked) -> bool {
            before.directory == after.directory
                && ["id", "cwd", "agent"]
                    .iter()
                    .all(|&k| before.info[k] == after.info[k])
                && before.meta["session_id"].is_string()
                && before.meta["session_id"] == after.meta["session_id"]
                && [
                    "connection_id",
                    "provider",
                    "auth",
                    "api_base",
                    "api_key_env",
                    "gateway",
                    "workdir",
                    "migration_id",
                ]
                .iter()
                .all(|&k| before.config[k] == after.config[k])
        }

        fn intact(before: &Parked, after: &Parked) -> bool {
            before.transcript == after.transcript
                && before.messages == after.messages
                && before.log == after.log
        }

        fn imported(chat: &Parked) -> bool {
            let data = serde_json::to_string(&(
                &chat.transcript,
                &chat.log,
                &chat.config,
                &chat.info,
                &chat.meta,
            ))
            .unwrap();
            [
                "delegate check",
                "delegate again",
                "agent reply",
                "agent encore",
                "must-not-persist",
            ]
            .iter()
            .any(|&word| data.contains(word))
        }

        fn calls(chat: &Parked) -> u64 {
            chat.meta["model_calls"].as_u64().unwrap()
        }

        fn exercise(case: u64) -> Vec<u64> {
            let target = if case == 1 { "parked" } else { "cobalt" };
            let target_code = model(&json!(target));
            let leave = matches!(case, 1..=3);
            let stale = matches!(case, 3 | 4);
            let challenge = matches!(case, 0 | 3 | 4);
            let tmp = tempfile::tempdir().unwrap();
            let base = tmp.path().canonicalize().unwrap();
            let home = base.join("home");
            let work = base.join("work");
            let probe = home.join("cut");
            fs::create_dir(&home).unwrap();
            fs::create_dir(&work).unwrap();
            let original = configure(&home);
            let config = home.join("config.json");
            let list = inode(&home.join(LIST));
            let mut bootstrap = terminal(&home, &work, &[]);
            bootstrap.wait("Ask anything");
            bootstrap.finish();
            let sessions = home.join("sessions");
            let dir = fs::read_dir(&sessions)
                .unwrap()
                .next()
                .unwrap()
                .unwrap()
                .path();
            let id = dir.file_name().unwrap().to_str().unwrap();
            let (history, input) = seed(&dir);
            let mut t = terminal(&home, &work, &["--resume", id]);
            t.wait(OLD);
            t.wait("? for shortcuts");
            let baseline = Parked::load(&dir);
            let seeded = baseline.edited(&history)
                && baseline
                    .log
                    .windows(2)
                    .filter(|w| *w == input.as_slice())
                    .count()
                    == 1
                && baseline.meta["transcript_edit_pending"] == true;
            assert!(
                seeded
                    && baseline.messages.is_none()
                    && baseline.info["id"] == id
                    && baseline.info["cwd"] == work.to_str().unwrap()
                    && baseline.config["connection_id"] == "native"
                    && baseline.config["auth"] == "none"
                    && baseline.config["api_base"] == original["api_base"]
                    && baseline.starts() == 0
                    && calls(&baseline) == 0
                    && names(&baseline, &original) == [1; 3]
            );
            let initial_old = hits(&mut t, OLD, true);
            let initial_edit = hits(&mut t, EDIT, false);
            let (bound, first) = prompt(&mut t, &probe, &dir, &work, &baseline);
            let active_old = hits(&mut t, OLD, false);
            let active_new = hits(&mut t, NEW, true);
            let (picked, warning) = choose(&mut t, target);
            assert_eq!(picked, target_code);
            let before = inode(&config);
            let bytes = fs::read(&config).unwrap();
            assert!(read(&home, "config.json") == original);
            if stale {
                invalidate(&home, &bytes);
            }
            t.send("\x1b[B");
            t.wait_for("❯ Return to Coder", "❯ Keep Antigravity");
            if !leave {
                t.send("\x1b[A");
                t.wait_for("❯ Keep Antigravity", "❯ Return to Coder");
            }
            // Sample *after* the external replacement. Even Leave → parked
            // should publish the native preference, not just unpark a banner.
            let chat_config = dir.join("config.json");
            let consent_home = inode(&config);
            let consent_chat = inode(&chat_config);
            let changed = consent_home != before;
            let equal = fs::read(&config).unwrap() == bytes;
            let held = Parked::load(&dir) == baseline
                && !file(&probe, "closed")
                && !file(&probe, "again")
                && sample(&probe, "first", ONE).count(9) == 1;
            assert!(held && equal && changed == stale && inode(&home.join(LIST)) == list);
            let outcome = answer(&mut t, target, leave, stale);
            let early = file(&probe, "closed");
            assert_eq!(early, outcome == 2);
            let controller = status(&mut t, outcome != 2);
            assert_eq!(controller, if outcome == 2 { target_code } else { 3 });
            let native = controller != 3;
            // A fresh /status is ordered after the command. A status update
            // from replay alone can precede /model and its two atomic saves.
            let published_home = inode(&config) != consent_home;
            assert_eq!(published_home, native);
            let published_chat = inode(&chat_config) != consent_chat;
            assert_eq!(published_chat, native);
            let after_old = hits(&mut t, OLD, native);
            let after_edit = hits(&mut t, EDIT, false);
            let after_new = hits(&mut t, NEW, !native);
            let after_private = hits(&mut t, PRIVATE, false);
            if native {
                let notice = format!("{target} · high");
                // The native banner is above the old reply; the slash-command
                // notice must be below it, not just in the idle footer.
                let view = t.visible();
                let (_, below) = view.split_once(OLD).unwrap();
                let (result, _) = below.split_once(CALLS).unwrap();
                assert!(result.lines().any(|l| l.trim() == notice));
            }
            let live = Parked::load(&dir);
            let home_live = read(&home, "config.json");
            let models = names(&live, &home_live);
            let mut expected = original.clone();
            if native {
                expected["model"] = json!(target);
                expected["connections"]["native"]["config"]["model"] = json!(target);
            }
            assert!(
                models == [if native { target_code } else { 1 }; 3]
                    && home_live == expected
                    && intact(&baseline, &live)
                    && identity(&baseline, &live)
            );
            if !native {
                assert!(live == baseline);
            }
            let follow_up = if challenge {
                assert!(!native);
                follow(&mut t, &probe, stale)
            } else {
                0
            };
            assert_eq!(
                follow_up,
                match case {
                    0 => 1,
                    3 | 4 => 2,
                    _ => 0,
                }
            );
            let again = hits(&mut t, AGAIN, follow_up == 1);
            let pre_quit = file(&probe, "closed");
            assert_eq!(pre_quit, early);
            // Historical bytes can catch a printed marker, never prove replay.
            let raw = t.finish();
            assert!(!raw.contains("must-not-persist") && !raw.contains("inert-fixture-marker"));
            let opened = opens(&probe);
            let drained = file(&probe, "closed");
            assert!(drained && opened == 1);
            let closed = fs::read(probe.join("closed")).unwrap();
            let peer = Receipt::wait(&probe, "closed");
            let leak = peer.1[10];
            let exact = peer.0 == (if follow_up == 1 { TWO } else { ONE })
                && peer.1 == [1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0]
                && file(&probe, "again") == (follow_up == 1)
                && file(&probe, "second") == (follow_up == 1);
            assert!(exact);
            let end = Parked::load(&dir);
            let joined = read(&home, "config.json");
            let starts = end.starts() - baseline.starts();
            let settled = calls(&end) - calls(&baseline);
            let items = end.transcript["items"].as_array().unwrap();
            let public = [0usize, 2]
                .into_iter()
                .filter(|&i| items.get(i) == Some(&history["items"][i]))
                .count() as u64;
            let private = items.get(1) == Some(&history["items"][1]);
            let foreign = imported(&end);
            let unchanged = intact(&baseline, &end);
            let same = identity(&baseline, &end);
            let saved = names(&end, &joined) == models && joined == expected && end == live;
            assert!(
                unchanged
                    && same
                    && saved
                    && !foreign
                    && public == 2
                    && private
                    && starts == 0
                    && settled == 0
            );
            let mut restart = terminal(&home, &work, &["--resume", id]);
            restart.wait(OLD);
            restart.wait("? for shortcuts");
            let restored = status(&mut restart, false);
            assert_eq!(restored, models[0]);
            let restart_old = hits(&mut restart, OLD, true);
            let restart_edit = hits(&mut restart, EDIT, false);
            let restart_new = hits(&mut restart, NEW, false);
            let restart_again = hits(&mut restart, AGAIN, false);
            assert_eq!(hits(&mut restart, PRIVATE, false), 0);
            restart.finish();
            let last = Parked::load(&dir);
            let profile = read(&home, "config.json");
            // Keep the failed byte-for-byte journal prediction observable.
            // A clean explicit resume, unlike refresh, adds exactly one
            // session marker bound to this chat without posting any work.
            let preserved = |last: &Parked, profile: &Value| {
                end.transcript == last.transcript
                    && end.messages == last.messages
                    && identity(&end, last)
                    && names(last, profile) == models
                    && profile == &joined
                    && !imported(last)
                    && fs::read_dir(&sessions).unwrap().count() == 1
            };
            let appended = |last: &Parked, n: usize| {
                last.log
                    .strip_prefix(end.log.as_slice())
                    .is_some_and(|tail| {
                        tail.len() == n
                            && tail.iter().all(|row| {
                                row["type"] == "session"
                                    && row["kind"] == "session"
                                    && row["schema"] == 1
                                    && row["resumed"] == true
                                    && row["id"] == id
                                    && row["path"] == json!(dir)
                                    && row["version"] == env!("CARGO_PKG_VERSION")
                            })
                    })
            };
            let idle = |last: &Parked| {
                opens(&probe) == opened
                    && fs::read(probe.join("closed")).unwrap() == closed
                    && last.starts() == 0
                    && calls(last) == 0
                    && !last.log.iter().any(|v| {
                        v["type"] == "usage"
                            || matches!(v["kind"].as_str(), Some("request_start" | "model_call"))
                    })
                    && inode(&home.join(LIST)) == list
                    && fs::read_to_string(home.join(LIST)).unwrap() == LISTING
                    && ["rpc", "auth.json", "models.json"]
                        .iter()
                        .all(|&f| !file(&home, f))
            };
            let first_saved = preserved(&last, &profile);
            let durable = intact(&end, &last) && first_saved;
            let quiet = idle(&last);
            let once = appended(&last, 1);
            assert!(!durable && first_saved && once && quiet);
            let mut repeat = terminal(&home, &work, &["--resume", id]);
            repeat.wait(OLD);
            repeat.wait("? for shortcuts");
            let second = status(&mut repeat, false);
            assert_eq!(second, models[0]);
            let second_old = hits(&mut repeat, OLD, true);
            let second_edit = hits(&mut repeat, EDIT, false);
            let second_new = hits(&mut repeat, NEW, false);
            let second_again = hits(&mut repeat, AGAIN, false);
            assert_eq!(hits(&mut repeat, PRIVATE, false), 0);
            repeat.finish();
            let final_chat = Parked::load(&dir);
            let second_saved = preserved(&final_chat, &read(&home, "config.json"));
            let twice = appended(&final_chat, 2) && final_chat.log.starts_with(&last.log);
            let second_quiet = idle(&final_chat);
            assert!(second_saved && twice && second_quiet);
            vec![
                case,
                target_code,
                leave.into(),
                challenge.into(),
                seeded.into(),
                initial_old,
                initial_edit,
                bound.into(),
                first.into(),
                active_old,
                active_new,
                picked,
                warning.into(),
                changed.into(),
                equal.into(),
                held.into(),
                outcome,
                early.into(),
                controller,
                after_old,
                after_edit,
                after_new,
                after_private,
                models[0],
                models[1],
                models[2],
                follow_up,
                again,
                pre_quit.into(),
                opened,
                peer.count(3),
                peer.count(5),
                peer.count(7),
                peer.count(8),
                peer.count(9),
                peer.0.len() as u64,
                drained.into(),
                exact.into(),
                leak,
                starts,
                settled,
                items.len() as u64,
                public,
                private.into(),
                foreign.into(),
                unchanged.into(),
                same.into(),
                saved.into(),
                restored,
                restart_old,
                restart_edit,
                restart_new,
                restart_again,
                durable.into(),
                quiet.into(),
                published_home.into(),
                published_chat.into(),
                first_saved.into(),
                (last.log.len() - end.log.len()) as u64,
                once.into(),
                second,
                second_old,
                second_edit,
                second_new,
                second_again,
                (final_chat.log.len() - end.log.len()) as u64,
                twice.into(),
                second_saved.into(),
                second_quiet.into(),
            ]
        }

        pub(super) fn run() {
            const KEY: &str = "CODER_TEST_RETURN_CUT";
            const RUN: [&str; 3] = ["--exact", "antigravity::return_cut", "--nocapture"];
            const TAG: &str = "RETURN_ROW:";
            if let Some(raw) = env::var_os(KEY) {
                assert!(
                    env::args_os().skip(1).eq(RUN.map(std::ffi::OsString::from))
                        && env::var_os("CODER_TEST_RECEIPTS").is_none()
                );
                let case: u64 = raw.to_str().unwrap().parse().unwrap();
                assert!(case < 5);
                let row = exercise(case);
                println!("\n{TAG}{}", serde_json::to_string(&row).unwrap());
                return;
            }
            // Keep Terminal::wait's screen diagnostics out of the producer.
            let mut rows = Vec::new();
            for case in 0u64..5 {
                let tmp = tempfile::tempdir().unwrap();
                let mut child = Command::new(env::current_exe().unwrap())
                    .args(RUN)
                    .env_clear()
                    .env(KEY, case.to_string())
                    .current_dir(tmp.path())
                    .env("HOME", tmp.path())
                    .env("TMPDIR", tmp.path())
                    .stdin(Stdio::null())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::null())
                    .process_group(0)
                    .spawn()
                    .unwrap();
                let Ok(Some(status)) = child.wait_timeout(Duration::from_secs(45)) else {
                    let _ = child.kill();
                    let _ = child.wait();
                    panic!("return cut {case} timed out");
                };
                assert!(status.success(), "return cut {case} failed");
                let out = child.wait_with_output().unwrap();
                let mut packets = std::str::from_utf8(&out.stdout)
                    .unwrap()
                    .lines()
                    .filter_map(|l| l.strip_prefix(TAG));
                let row: Vec<u64> =
                    serde_json::from_str(packets.next().expect("missing return packet")).unwrap();
                assert!(row.len() == 69 && row[0] == case && packets.next().is_none());
                rows.push(row);
            }
            receipts::observe("returnCut.json", &rows);
        }
    }
}
