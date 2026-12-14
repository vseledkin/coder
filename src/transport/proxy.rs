//! Connect steering sockets directly or through an HTTP or HTTPS proxy.

// Rust guideline compliant 2026-08-12

use anyhow::{Context, Result, ensure};
use base64::{Engine, engine::general_purpose::STANDARD};
use percent_encoding::percent_decode_str;
use reqwest::Url;
use std::{env, net::IpAddr};
use tokio::{
    io::{AsyncReadExt, AsyncWriteExt},
    net::TcpStream,
};
use tokio_rustls::{
    TlsConnector,
    rustls::{ClientConfig, RootCertStore, pki_types::ServerName},
};
use tokio_tungstenite::{MaybeTlsStream, tungstenite::http::Uri};

fn setting(key: &str) -> Option<String> {
    let read = |name: &str| env::var(name).ok().filter(|s| !s.trim().is_empty());
    read(&key.to_ascii_lowercase()).or_else(|| {
        // In CGI, HTTP_PROXY can originate in an incoming Proxy header.
        if key == "HTTP_PROXY" && env::var_os("REQUEST_METHOD").is_some() {
            None
        } else {
            read(key)
        }
    })
}

pub(super) fn local(host: &str) -> bool {
    let name = host.trim_matches(['[', ']']).trim_end_matches('.');
    name.eq_ignore_ascii_case("localhost")
        || name.parse::<IpAddr>().is_ok_and(|ip| {
            let ip = ip.to_canonical();
            ip.is_loopback() || ip.is_unspecified()
        })
}

fn bypass(host: &str, port: u16, exceptions: &str) -> bool {
    let host = host.trim_end_matches('.').to_ascii_lowercase();
    let ip = host.parse::<IpAddr>().ok();
    if local(&host) {
        return true;
    }
    exceptions.to_ascii_lowercase().split(',').any(|rule| {
        let rule = rule.trim();
        if rule == "*" {
            return true;
        }
        if let Some(ip) = ip
            && let Ok(net) = rule.parse::<ipnet::IpNet>()
        {
            return net.contains(&ip);
        }
        let domain = rule
            .strip_suffix(&format!(":{port}"))
            .filter(|_| rule.starts_with('[') || rule.matches(':').count() == 1)
            .unwrap_or(rule)
            .trim_matches(['[', ']'])
            .trim_start_matches("*.")
            .trim_matches('.');
        if let Some(ip) = ip {
            return domain.parse::<IpAddr>() == Ok(ip);
        }
        !domain.is_empty() && (host == domain || host.ends_with(&format!(".{domain}")))
    })
}

// A refused upgrade must not send a local request to a proxy on fallback.
// reqwest's automatic exclusions alone do not cover loopback or host:port.
pub(super) fn http_client(base: &str) -> reqwest::ClientBuilder {
    let builder = reqwest::Client::builder();
    let direct = Url::parse(base).ok().is_some_and(|url| {
        let (Some(host), Some(port)) = (url.host_str(), url.port_or_known_default()) else {
            return false;
        };
        bypass(
            host.trim_matches(['[', ']']),
            port,
            &setting("NO_PROXY").unwrap_or_default(),
        )
    });
    if direct { builder.no_proxy() } else { builder }
}

fn request(host: &str, port: u16, proxy: &Url) -> String {
    let authority = if host.contains(':') {
        format!("[{host}]:{port}")
    } else {
        format!("{host}:{port}")
    };
    let mut header = format!("CONNECT {authority} HTTP/1.1\r\nHost: {authority}\r\n");
    if !proxy.username().is_empty() || proxy.password().is_some() {
        let mut user = percent_decode_str(proxy.username()).collect::<Vec<_>>();
        user.push(b':');
        user.extend(percent_decode_str(proxy.password().unwrap_or_default()));
        header.push_str(&format!(
            "Proxy-Authorization: Basic {}\r\n",
            STANDARD.encode(user)
        ));
    }
    header.push_str("\r\n");
    header
}

pub(super) async fn connect(uri: &Uri) -> Result<MaybeTlsStream<TcpStream>> {
    let host = uri
        .host()
        .context("Missing service host")?
        .trim_matches(['[', ']']);
    let secure = uri.scheme_str() == Some("wss");
    let port = uri.port_u16().unwrap_or(if secure { 443 } else { 80 });
    let proxy = if bypass(host, port, &setting("NO_PROXY").unwrap_or_default()) {
        None
    } else {
        secure
            .then(|| setting("HTTPS_PROXY"))
            .flatten()
            .or_else(|| setting("HTTP_PROXY"))
            .or_else(|| setting("ALL_PROXY"))
    };
    let Some(proxy) = proxy else {
        return Ok(MaybeTlsStream::Plain(
            TcpStream::connect((host, port)).await?,
        ));
    };
    let proxy = Url::parse(&proxy)?;
    ensure!(
        matches!(proxy.scheme(), "http" | "https"),
        "Unsupported WebSocket proxy"
    );
    let proxy_host = proxy
        .host_str()
        .context("Missing proxy host")?
        .trim_matches(['[', ']']);
    let tls = proxy.scheme() == "https";
    let tcp = TcpStream::connect((
        proxy_host,
        proxy
            .port_or_known_default()
            .context("Missing proxy port")?,
    ))
    .await?;
    let mut stream = if tls {
        let roots = RootCertStore::from_iter(webpki_roots::TLS_SERVER_ROOTS.iter().cloned());
        #[allow(
            deprecated,
            reason = "Use the same ring TLS provider as reqwest and tungstenite"
        )]
        let cfg = ClientConfig::builder_with_provider(
            tokio_rustls::rustls::crypto::ring::default_provider().into(),
        )
        .with_safe_default_protocol_versions()?
        .with_root_certificates(roots)
        .with_no_client_auth();
        let name = ServerName::try_from(proxy_host.to_owned())?;
        MaybeTlsStream::Rustls(
            TlsConnector::from(std::sync::Arc::new(cfg))
                .connect(name, tcp)
                .await?,
        )
    } else {
        MaybeTlsStream::Plain(tcp)
    };
    stream
        .write_all(request(host, port, &proxy).as_bytes())
        .await?;
    stream.flush().await?;
    // Stop exactly at the header boundary. Tunnel bytes belong to the inner connection.
    let mut response = Vec::new();
    while !response.ends_with(b"\r\n\r\n") {
        ensure!(response.len() < 65536, "Oversized proxy response");
        response.push(stream.read_u8().await?);
    }
    let mut lines = response.split(|&b| b == b'\n');
    let line = std::str::from_utf8(lines.next().unwrap_or_default())?;
    let mut parts = line.split_ascii_whitespace();
    ensure!(
        matches!(parts.next(), Some("HTTP/1.0" | "HTTP/1.1")),
        "Invalid proxy response"
    );
    let status = parts
        .next()
        .context("Missing proxy status")?
        .parse::<u16>()?;
    if status == 429 || (500..=599).contains(&status) {
        let delay = lines.find_map(|line| {
            let (key, value) = std::str::from_utf8(line).ok()?.split_once(':')?;
            if !key.eq_ignore_ascii_case("retry-after") {
                return None;
            }
            super::retry::retry_after(value.trim(), crate::auth::now())
        });
        return Err(super::Retry {
            cause: if status == 429 {
                super::Cause::Stream
            } else {
                super::Cause::Server
            },
            delay,
            status: Some(status),
            reason: format!("Proxy tunnel failed (HTTP {status})"),
        }
        .into());
    }
    ensure!(status == 200, "Proxy refused the tunnel");
    Ok(stream)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn proxy_bypass_and_authority() {
        for name in [
            "::1",
            "127.0.0.1",
            "localhost",
            "10.0.0.7",
            "Example.test",
            "abc.example.test",
            "api.test",
        ] {
            assert!(bypass(name, 443, ".example.test,10.0.0.0/8,api.test:443"));
        }
        assert!(!bypass("badexample.test", 443, "example.test"));
        assert!(!bypass("api.test", 80, "api.test:443"));
        assert!(bypass("2001:db8::1", 443, "[2001:db8::1]:443"));
        assert!(bypass("2001:db8::1", 443, "[2001:0db8:0:0:0:0:0:1]:443"));
        assert!(!bypass("2001:db8::1", 80, "[2001:db8::1]:443"));
        assert!(bypass("::ffff:127.0.0.1", 80, ""));
        let proxy = Url::parse("http://user:p%40ss@proxy.test:8080").unwrap();
        for (host, authority) in [
            ("2001:db8::1", "[2001:db8::1]:443"),
            ("api.test", "api.test:443"),
        ] {
            assert_eq!(
                request(host, 443, &proxy),
                format!(
                    "CONNECT {authority} HTTP/1.1\r\nHost: {authority}\r\nProxy-Authorization: Basic dXNlcjpwQHNz\r\n\r\n"
                )
            );
        }
    }
}
