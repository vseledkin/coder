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
    [key.to_lowercase(), key.into()]
        .into_iter()
        .find_map(|k| env::var(k).ok().filter(|s| !s.trim().is_empty()))
}

fn bypass(host: &str, port: u16, exceptions: &str) -> bool {
    let host = host.trim_end_matches('.').to_ascii_lowercase();
    let ip = host.parse::<IpAddr>().ok();
    if host == "localhost" || ip.is_some_and(|i| i.is_loopback()) {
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
        !domain.is_empty()
            && (host == domain || (ip.is_none() && host.ends_with(&format!(".{domain}"))))
    })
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
    let line = response.split(|&b| b == b'\r').next().unwrap_or_default();
    ensure!(
        line.starts_with(b"HTTP/") && line.split(|&b| b == b' ').nth(1) == Some(b"200"),
        "Proxy refused the tunnel"
    );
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
