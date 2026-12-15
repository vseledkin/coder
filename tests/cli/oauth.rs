//! Exercise remote sign-in with an OS-assigned or occupied loopback port.

// Rust guideline compliant 2026-08-12

use super::{Fixture, Url, design::observe, parse};
use std::{
    io::{BufRead, BufReader},
    time::{Duration, Instant},
};

#[test]
fn ssh_callback_uses_the_bound_port_and_ignores_unrelated_requests() {
    let http = reqwest::blocking::Client::builder()
        .no_proxy()
        .timeout(Duration::from_secs(5))
        .build()
        .unwrap();
    let mut rows = Vec::new();
    for occupied in [false, true] {
        for (case, query) in [
            "error=access_denied",
            "client_id=issued",
            "code=real",
            "code=real&client_id=dynamic_agent_client",
            "code=real&client_id=issued",
            "code=real&client_id=issued",
        ]
        .into_iter()
        .enumerate()
        {
            let f = Fixture::new();
            // The simulated issuer already owns this address until the test ends.
            let requested = if occupied {
                Url::parse(&f.base).unwrap().port().unwrap()
            } else {
                0
            };
            let mut child = f
                .cmd(&["login", "--port", &requested.to_string(), "--no-browser"])
                .env(
                    if occupied {
                        "SSH_TTY"
                    } else {
                        "SSH_CONNECTION"
                    },
                    "test",
                )
                .spawn()
                .unwrap();
            let mut lines = BufReader::new(child.stdout.take().unwrap()).lines();
            let link = lines
                .find_map(|line| line.ok().filter(|s| s.starts_with("http")))
                .unwrap();
            std::thread::spawn(move || for _ in lines {});
            let p = parse(&link);
            let callback = Url::parse(&p["redirect_uri"]).unwrap();
            assert_eq!(callback.host_str(), Some("127.0.0.1"));
            assert_eq!(callback.path(), "/auth/callback");
            let actual = callback.port_or_known_default().unwrap();
            assert_ne!(actual, requested);
            let status = |url: Url| u64::from(http.get(url).send().unwrap().status().as_u16());
            let wrong_path = status(callback.join("/favicon.ico").unwrap());
            let wrong_state = status(callback.join("?state=wrong&error=access_denied").unwrap());
            let result = status(
                callback
                    .join(&format!("?state={}&{query}", p["state"]))
                    .unwrap(),
            );
            let mut exchanges = 0;
            let start = Instant::now();
            while child.try_wait().unwrap().is_none() {
                if start.elapsed() > Duration::from_secs(6) {
                    let _ = child.kill();
                    panic!("login stalled: {:?}", child.wait_with_output());
                }
                if let Some(req) = f.server.recv_timeout(Duration::from_millis(10)).unwrap() {
                    exchanges += 1;
                    let nonce = if case == 4 { "unrelated" } else { &p["nonce"] };
                    f.exchange_grant(req, &p, "user", nonce, &p["scope"]);
                }
            }
            let out = child.wait_with_output().unwrap();
            let err = String::from_utf8(out.stderr).unwrap();
            let correct = err.contains(&format!("ssh -L {actual}:127.0.0.1:{actual} "));
            assert!(
                correct && !err.contains(&format!("ssh -L {requested}:")),
                "{err}"
            );
            let saved = f.home.path().join("auth.json").try_exists().unwrap();
            assert_eq!(saved, case == 5);
            assert_eq!(out.status.success(), saved);
            assert_eq!(exchanges, u64::from(case >= 4));
            rows.push(vec![
                u64::from(occupied),
                case as u64,
                u64::from(correct),
                wrong_path,
                wrong_state,
                result,
                exchanges,
                u64::from(out.status.success()),
                u64::from(saved),
            ]);
        }
    }
    observe("loginCallbacks.json", &rows);
}
