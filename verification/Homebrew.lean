/- Compare Homebrew's selected URL and downloaded bytes with the independently
   verified immutable release. No formula source or build output is imported. -/
def package : String → String → Option (String × String)
  | "Darwin", "arm64" => some ("aarch64-apple-darwin",
      "52356f93517a2d78224ede1b818584d0ad57d2eeef25c1e4df527f757ed69e57")
  | "Linux", "aarch64" => some ("aarch64-unknown-linux-gnu",
      "3cf096248788d29fe957bc7746832b4a8cfb556526fc79804a2e32ee1f9eab87")
  | "Linux", "x86_64" => some ("x86_64-unknown-linux-gnu",
      "0fbdef363caa58f56f8f4fa4093f748e01314c88132006d896ebe355774f9d00")
  | _, _ => none

def accepts (os arch url digest : String) : Bool :=
  match package os arch with
  | none => false
  | some (target, hash) =>
    url == "https://github.com/vseledkin/coder/releases/download/v0.1.2/coder-0.1.2-" ++ target ++ ".tar.gz" &&
      digest == hash

theorem approvedPair (os arch url digest : String) (h : accepts os arch url digest) :
    ∃ target, package os arch = some (target, digest) ∧
      url = "https://github.com/vseledkin/coder/releases/download/v0.1.2/coder-0.1.2-" ++ target ++ ".tar.gz" := by
  unfold accepts at h
  split at h
  · contradiction
  · rename_i target hash hp
    simp at h
    exact ⟨target, h.2.symm ▸ hp, h.1⟩

theorem noIntelMac (url digest : String) : accepts "Darwin" "x86_64" url digest = false := by rfl

def main (args : List String) : IO Unit := do
  let [os, arch, url, digest] := args | throw (IO.userError "Expected OS, architecture, URL and SHA-256")
  unless accepts os arch url digest do
    throw (IO.userError "Unexpected Homebrew release archive for this host")
