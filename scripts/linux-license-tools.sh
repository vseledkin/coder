#!/usr/bin/env bash
# Install the reviewed native Cargo license tools on a disposable Linux runner.
set -euo pipefail
cd "$RUNNER_TEMP"
mkdir license-tools
arch=$(uname -m)
install_tool() {
  local name="$1-$2-$arch-unknown-linux-musl"
  curl --fail --silent --show-error --location --retry 3 \
    "https://github.com/EmbarkStudios/$1/releases/download/$2/$name.tar.gz" -o "$name.tar.gz"
  echo "$3  $name.tar.gz" | sha256sum --check
  tar -C license-tools -xzf "$name.tar.gz" --strip-components=1 "$name/$1"
}
case "$arch" in
  x86_64)
    install_tool cargo-deny 0.22.3 f035cdae94653ba549241b4ef9e442b35649e9f7f5c1ee462381571763a9ff8c
    install_tool cargo-about 0.9.3 3ad1e94ea1e63d69d1961f4fb15ccbbe9575d906111f96d2cb4dce6df48f71b4 ;;
  aarch64)
    install_tool cargo-deny 0.22.3 7058ed596d0c395c793f8b9da2a5f9c1701bcf80988bead0e3774b30fc15b68d
    install_tool cargo-about 0.9.3 eb4d9ff6ebd2518152a8308729431a04b3836e71d2bd5ead7aea69f91a71162e ;;
  *) echo 'Unsupported architecture' >&2; exit 1 ;;
esac
echo "$RUNNER_TEMP/license-tools" >> "$GITHUB_PATH"
