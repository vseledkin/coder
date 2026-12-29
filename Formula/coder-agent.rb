class CoderAgent < Formula
  desc "Terminal coding agent with interactive and scripted sessions"
  homepage "https://github.com/vseledkin/coder"
  version "0.1.2"
  license "MIT"

  on_macos do
    url "https://github.com/vseledkin/coder/releases/download/v0.1.2/coder-0.1.2-aarch64-apple-darwin.tar.gz"
    sha256 "52356f93517a2d78224ede1b818584d0ad57d2eeef25c1e4df527f757ed69e57"

    depends_on arch: :arm64
  end

  on_linux do
    depends_on "alsa-lib" if version >= Version.new("0.1.3")
    on_arm do
      url "https://github.com/vseledkin/coder/releases/download/v0.1.2/coder-0.1.2-aarch64-unknown-linux-gnu.tar.gz"
      sha256 "3cf096248788d29fe957bc7746832b4a8cfb556526fc79804a2e32ee1f9eab87"
    end
    on_intel do
      url "https://github.com/vseledkin/coder/releases/download/v0.1.2/coder-0.1.2-x86_64-unknown-linux-gnu.tar.gz"
      sha256 "0fbdef363caa58f56f8f4fa4093f748e01314c88132006d896ebe355774f9d00"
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
