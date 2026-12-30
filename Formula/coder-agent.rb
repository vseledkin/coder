class CoderAgent < Formula
  desc "Terminal coding agent with interactive and scripted sessions"
  homepage "https://github.com/vseledkin/coder"
  version "0.1.3"
  license "MIT"

  on_macos do
    url "https://github.com/vseledkin/coder/releases/download/v0.1.3/coder-0.1.3-aarch64-apple-darwin.tar.gz"
    sha256 "22259f0d0750b397be99173c2fd11e77ffc2b4f14aec303edb3d0d2fa32a4a5d"

    depends_on arch: :arm64
  end

  on_linux do
    depends_on "alsa-lib" if version >= Version.new("0.1.3")
    on_arm do
      url "https://github.com/vseledkin/coder/releases/download/v0.1.3/coder-0.1.3-aarch64-unknown-linux-gnu.tar.gz"
      sha256 "b1774cea46ebcc30671e115680e533785c481dfa350e91d3040314de48f73726"
    end
    on_intel do
      url "https://github.com/vseledkin/coder/releases/download/v0.1.3/coder-0.1.3-x86_64-unknown-linux-gnu.tar.gz"
      sha256 "f09ff1dffdd78d9d529f51818da772358dcbde57f924ea71d0b41073d4e1e491"
    end
  end

  conflicts_with "coder", because: "both install a `coder` executable"

  def install
    if OS.linux? && OS::Linux::Glibc.system_version < Version.new("2.39")
      odie "Coder's prebuilt Linux binaries require glibc 2.39 or newer."
    end

    bin.install "coder"
    bin.install "coder-voice" if version >= Version.new("0.1.3")
    pkgshare.install "LICENSE", "LICENSE-Freehand", "LICENSE-models.dev", "LICENSE-pi-mono",
                     "THIRD_PARTY_NOTICES.md", "DEPENDENCY_LICENSES.txt"
  end

  test do
    assert_equal "coder #{version}", shell_output("#{bin}/coder --version").strip
    if version >= Version.new("0.1.3")
      assert_equal "coder-voice #{version}", shell_output("#{bin}/coder-voice --version").strip
    end
    assert_match "--allow-bash", shell_output("#{bin}/coder --help")
  end
end
