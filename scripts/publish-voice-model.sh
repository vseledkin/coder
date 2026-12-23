#!/bin/sh
# Mirror the default /voice model as an asset of the models-v1 release.
#
# Coder downloads ggml-large-v3-turbo-q5_0.bin from this release first and
# from Hugging Face second (src/terminal/voice.rs, MODEL_URLS). The tag is
# independent of Coder versions, so every build keeps one stable address.
#
# This script changes a public GitHub release. Run it yourself, after the
# maintainer approval that AGENTS.md requires:
#
#   sh scripts/publish-voice-model.sh            # check and print the plan
#   sh scripts/publish-voice-model.sh --publish  # create the release and upload
#
# Requirements: curl, shasum or sha1sum, and an authenticated gh CLI.
set -eu

file=ggml-large-v3-turbo-q5_0.bin
sha1=e050f7970618a659205450ad97eb95a18d69c9ee   # whisper.cpp models/README.md
source=https://huggingface.co/ggerganov/whisper.cpp/resolve/main/$file
repo=vseledkin/coder
tag=models-v1
dir=${TMPDIR:-/tmp}/coder-voice-model
mkdir -p "$dir"

if [ ! -f "$dir/$file" ]; then
    echo "Downloading $file (574 MB) from Hugging Face"
    curl -fL --retry 3 -C - -o "$dir/$file.part" "$source"
    mv "$dir/$file.part" "$dir/$file"
fi

digest() {
    if command -v sha1sum >/dev/null; then sha1sum "$1" | cut -d' ' -f1
    else shasum -a 1 "$1" | cut -d' ' -f1; fi
}
sha256() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1
    else shasum -a 256 "$1" | cut -d' ' -f1; fi
}

got=$(digest "$dir/$file")
if [ "$got" != "$sha1" ]; then
    echo "SHA-1 mismatch: got $got, whisper.cpp publishes $sha1" >&2
    exit 1
fi
echo "SHA-1   $got (matches whisper.cpp)"
echo "SHA-256 $(sha256 "$dir/$file")"
echo "Size    $(wc -c < "$dir/$file") bytes"

notes="Speech model for /voice: Whisper large-v3-turbo quantized to q5_0 (ggml), \
copied unchanged from https://huggingface.co/ggerganov/whisper.cpp. \
Whisper weights are released by OpenAI under the MIT license. SHA-1 $sha1."

if [ "${1:-}" != "--publish" ]; then
    echo
    echo "Plan: gh release create $tag --repo $repo --title 'Voice models v1' --latest=false"
    echo "      and upload $dir/$file"
    echo "Run again with --publish to do it."
    exit 0
fi

gh release create "$tag" --repo "$repo" --title "Voice models v1" \
    --notes "$notes" --latest=false "$dir/$file"
echo "Published https://github.com/$repo/releases/download/$tag/$file"
