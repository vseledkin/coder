/- Compare Homebrew's selected URL and downloaded bytes with the independently
   verified immutable release. No formula source or build output is imported. -/
def package : String → String → Option (String × String)
  | "Darwin", "arm64" => some ("aarch64-apple-darwin",
      "22259f0d0750b397be99173c2fd11e77ffc2b4f14aec303edb3d0d2fa32a4a5d")
  | "Linux", "aarch64" => some ("aarch64-unknown-linux-gnu",
      "b1774cea46ebcc30671e115680e533785c481dfa350e91d3040314de48f73726")
  | "Linux", "x86_64" => some ("x86_64-unknown-linux-gnu",
      "f09ff1dffdd78d9d529f51818da772358dcbde57f924ea71d0b41073d4e1e491")
  | _, _ => none

def accepts (os arch url digest : String) : Bool :=
  match package os arch with
  | none => false
  | some (target, hash) =>
    url == "https://github.com/vseledkin/coder/releases/download/v0.1.3/coder-0.1.3-" ++ target ++ ".tar.gz" &&
      digest == hash

theorem approvedPair (os arch url digest : String) (h : accepts os arch url digest) :
    ∃ target, package os arch = some (target, digest) ∧
      url = "https://github.com/vseledkin/coder/releases/download/v0.1.3/coder-0.1.3-" ++ target ++ ".tar.gz" := by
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
