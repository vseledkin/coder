import Coder.System.Levels
import Coder.Compaction

/- Catalog authority. Rates are integer milli-USD per million tokens in
   input, cached read, short cache write, output order. Zero in an optional
   capacity or time column means absent. An empty rate list means unknown. -/
namespace Coder.Catalog

structure Entry where
  id : String
  window : Nat
  input : Nat
  output : Nat
  codexDefault : Nat
  codexMax : Nat
  threshold : Nat
  base : List Nat
  long : List Nat
  fallback : Bool
  snapshot : Nat
  checked : Nat

-- The import time of the legacy table says nothing about price freshness.
@[coder_level 0] def snapshot : Nat := 1797325037

@[coder_level 0] def offline : List Entry := [
  ⟨"claude-fable-5", 1000000, 0, 0, 0, 0, 0, [10000,1000,12500,50000], [], false, snapshot, 0⟩,
  ⟨"claude-fable-5-1", 1000000, 0, 0, 0, 0, 0, [10000,250,12500,50000], [], false, snapshot, 0⟩,
  ⟨"claude-fable-5-2", 1000000, 0, 0, 0, 0, 0, [8000,200,10000,40000], [], false, snapshot, 0⟩,
  ⟨"claude-haiku-4-5", 200000, 0, 0, 0, 0, 0, [1000,100,1250,5000], [], false, snapshot, 0⟩,
  ⟨"claude-haiku-5-5", 1000000, 0, 0, 0, 0, 100000, [100,10,125,500], [500,50,625,2500], false, snapshot, 0⟩,
  ⟨"claude-opus-4-5", 200000, 0, 0, 0, 0, 0, [5000,500,6250,25000], [], false, snapshot, 0⟩,
  ⟨"claude-opus-4-6", 1000000, 0, 0, 0, 0, 0, [5000,500,6250,25000], [], false, snapshot, 0⟩,
  ⟨"claude-opus-4-7", 1000000, 0, 0, 0, 0, 0, [5000,500,6250,25000], [], false, snapshot, 0⟩,
  ⟨"claude-opus-4-8", 1000000, 0, 0, 0, 0, 0, [5000,500,6250,25000], [], false, snapshot, 0⟩,
  ⟨"claude-opus-5", 1000000, 0, 0, 0, 0, 0, [5000,500,6250,25000], [], false, snapshot, 0⟩,
  ⟨"claude-opus-5-5", 1000000, 0, 0, 0, 0, 0, [4000,200,5000,20000], [], false, snapshot, 0⟩,
  ⟨"claude-sonnet-4-5", 200000, 0, 0, 0, 0, 0, [3000,300,3750,15000], [], false, snapshot, 0⟩,
  ⟨"claude-sonnet-4-6", 1000000, 0, 0, 0, 0, 0, [3000,300,3750,15000], [], false, snapshot, 0⟩,
  ⟨"claude-sonnet-5", 1000000, 0, 0, 0, 0, 0, [2000,200,2500,10000], [], false, snapshot, 0⟩,
  ⟨"claude-sonnet-5-5", 1000000, 0, 0, 0, 0, 0, [2000,200,2500,10000], [], false, snapshot, 0⟩,
  ⟨"deepseek-chat", 128000, 0, 0, 0, 0, 0, [280,28,280,420], [], false, snapshot, 0⟩,
  ⟨"deepseek-reasoner", 128000, 0, 0, 0, 0, 0, [280,28,280,420], [], false, snapshot, 0⟩,
  ⟨"deepseek-v4-flash", 1048576, 0, 0, 0, 0, 0, [150,3,150,600], [], false, snapshot, 0⟩,
  ⟨"deepseek-v4-pro", 1048576, 0, 0, 0, 0, 0, [660,22,660,1980], [], false, snapshot, 0⟩,
  ⟨"deepseek-v4.1-flash", 1048576, 0, 0, 0, 0, 0, [150,3,150,600], [], false, snapshot, 0⟩,
  ⟨"devstral-2512", 262144, 0, 0, 0, 0, 0, [], [], false, snapshot, 0⟩,
  ⟨"gemini-2.5-flash", 1048576, 0, 0, 0, 0, 0, [300,30,300,2500], [], false, snapshot, 0⟩,
  ⟨"gemini-2.5-flash-lite", 0, 0, 0, 0, 0, 0, [100,10,100,400], [], false, snapshot, 0⟩,
  ⟨"gemini-2.5-pro", 1048576, 0, 0, 0, 0, 200000, [1250,125,1250,10000], [2500,250,2500,15000], false, snapshot, 0⟩,
  ⟨"gemini-3.1-pro-preview", 1048576, 0, 0, 0, 0, 0, [], [], false, snapshot, 0⟩,
  ⟨"gemini-3.8-flash", 1048576, 0, 0, 0, 0, 0, [], [], false, snapshot, 0⟩,
  ⟨"gemini-4-argon", 1048576, 0, 0, 0, 0, 0, [2000,100,2000,10000], [], false, snapshot, 0⟩,
  ⟨"gemini-4-carbon", 1048576, 0, 0, 0, 0, 0, [2000,100,2000,10000], [], false, snapshot, 0⟩,
  ⟨"gemini-4-hydrogen", 1048576, 0, 0, 0, 0, 0, [1500,75,1500,7500], [], false, snapshot, 0⟩,
  ⟨"gemini-4-neon", 1048576, 0, 0, 0, 0, 0, [3000,150,3000,15000], [], false, snapshot, 0⟩,
  ⟨"glm-4.7", 200000, 0, 0, 0, 0, 0, [600,110,600,2200], [], false, snapshot, 0⟩,
  ⟨"glm-5", 200000, 0, 0, 0, 0, 0, [1000,200,1000,3200], [], false, snapshot, 0⟩,
  ⟨"glm-5.3", 1048576, 0, 0, 0, 0, 0, [1400,260,1400,4400], [], false, snapshot, 0⟩,
  ⟨"glm-5.3-flash", 1048576, 0, 0, 0, 0, 0, [], [], false, snapshot, 0⟩,
  ⟨"gpt-5.6-luna", 272000, 0, 0, 0, 0, 272000, [200,20,250,1200], [400,40,500,1800], false, snapshot, 0⟩,
  ⟨"gpt-5.6-sol", 272000, 0, 0, 0, 0, 272000, [4000,400,5000,20000], [8000,800,10000,30000], false, snapshot, 0⟩,
  ⟨"gpt-5.6-terra", 272000, 0, 0, 0, 0, 272000, [2000,200,2500,12000], [4000,400,5000,18000], false, snapshot, 0⟩,
  ⟨"gpt-6-astra", 272000, 0, 0, 0, 0, 272000, [10000,1000,12500,50000], [20000,2000,25000,75000], false, snapshot, 0⟩,
  ⟨"gpt-6-luna", 272000, 0, 0, 0, 0, 272000, [100,10,125,500], [200,20,250,750], false, snapshot, 0⟩,
  ⟨"gpt-6-sol", 272000, 0, 0, 0, 0, 272000, [2000,200,2500,10000], [4000,400,5000,15000], false, snapshot, 0⟩,
  ⟨"gpt-6.1-sol", 500000, 0, 0, 0, 0, 272000, [2000,100,2500,10000], [4000,200,5000,15000], false, snapshot, 0⟩,
  ⟨"gpt-6.1-terra", 1050000, 0, 0, 0, 0, 272000, [1000,50,1250,5000], [2000,100,2500,7500], false, snapshot, 0⟩,
  ⟨"gpt-6.2-astra", 1050000, 0, 0, 0, 0, 272000, [8000,400,10000,40000], [16000,800,20000,60000], false, snapshot, 0⟩,
  ⟨"gpt-6.2-sol", 1050000, 0, 0, 0, 0, 272000, [2000,100,2500,10000], [4000,200,5000,15000], false, snapshot, 0⟩,
  ⟨"gpt-6.3-astra", 1050000, 0, 0, 0, 0, 272000, [8000,400,10000,40000], [16000,800,20000,60000], true, snapshot, 0⟩,
  ⟨"gpt-oss-120b", 131072, 0, 0, 0, 0, 0, [150,75,150,600], [], false, snapshot, 0⟩,
  ⟨"grok-4", 256000, 0, 0, 0, 0, 0, [3000,750,3000,15000], [], false, snapshot, 0⟩,
  ⟨"grok-4.5", 500000, 0, 0, 0, 0, 0, [], [], false, snapshot, 0⟩,
  ⟨"grok-4.6", 500000, 0, 0, 0, 0, 0, [], [], false, snapshot, 0⟩,
  ⟨"grok-4.7", 500000, 0, 0, 0, 0, 200000, [2000,500,2000,6000], [4000,1000,4000,12000], false, snapshot, 0⟩,
  ⟨"kimi-k2.6", 262144, 0, 0, 0, 0, 0, [600,100,600,3000], [], false, snapshot, 0⟩,
  ⟨"kimi-k2.7-code", 262144, 0, 0, 0, 0, 0, [600,100,600,3500], [], false, snapshot, 0⟩,
  ⟨"kimi-k3", 1048576, 0, 0, 0, 0, 0, [2000,200,3000,10000], [], false, snapshot, 0⟩,
  ⟨"kimi-k3.1-pro", 1048576, 0, 0, 0, 0, 0, [2000,200,2000,10000], [], false, snapshot, 0⟩,
  ⟨"minimax-m3", 1000000, 0, 0, 0, 0, 512000, [300,60,300,1200], [600,120,600,2400], false, snapshot, 0⟩,
  ⟨"minimax-m3.1-flash", 1048576, 0, 0, 0, 0, 0, [150,15,150,600], [], false, snapshot, 0⟩,
  ⟨"mistral-large-4", 1048576, 0, 0, 0, 0, 0, [700,70,700,2100], [], false, snapshot, 0⟩,
  ⟨"mistral-large-4-0", 1048576, 0, 0, 0, 0, 0, [], [], false, snapshot, 0⟩,
  ⟨"qwen3.8-flash", 1000000, 0, 0, 0, 0, 0, [150,16,200,470], [], false, snapshot, 0⟩,
  ⟨"qwen3.8-max", 1000000, 0, 0, 0, 0, 0, [2000,250,2500,6000], [], false, snapshot, 0⟩,
  ⟨"qwen4-max", 1000000, 0, 0, 0, 0, 0, [], [], false, snapshot, 0⟩]

@[coder_level 0] def openai : List Entry := [
  ⟨"gpt-5.6-luna", 1050000, 0, 128000, 0, 0, 272000, [200,20,250,1200], [400,40,500,1800], false, snapshot, snapshot⟩,
  ⟨"gpt-5.6-sol", 1050000, 0, 128000, 0, 0, 272000, [5000,500,6250,30000], [10000,1000,12500,45000], false, snapshot, snapshot⟩,
  ⟨"gpt-5.6-terra", 1050000, 0, 128000, 0, 0, 272000, [2000,200,2500,12000], [4000,400,5000,18000], false, snapshot, snapshot⟩,
  ⟨"gpt-6-astra", 1050000, 0, 128000, 0, 0, 272000, [10000,1000,12500,50000], [20000,2000,25000,75000], false, snapshot, snapshot⟩,
  ⟨"gpt-6-luna", 1050000, 0, 128000, 0, 0, 272000, [100,10,125,500], [200,20,250,750], false, snapshot, snapshot⟩,
  ⟨"gpt-6-sol", 1050000, 0, 128000, 0, 0, 272000, [2000,200,2500,10000], [4000,400,5000,15000], false, snapshot, snapshot⟩,
  ⟨"gpt-6.1-sol", 1050000, 0, 128000, 0, 0, 272000, [2000,100,2500,10000], [4000,200,5000,15000], false, snapshot, snapshot⟩,
  ⟨"gpt-6.1-terra", 1050000, 0, 128000, 0, 0, 272000, [1000,50,1250,5000], [2000,100,2500,7500], false, snapshot, snapshot⟩,
  ⟨"gpt-6.2-astra", 1050000, 922000, 128000, 0, 0, 272000, [8000,400,10000,40000], [16000,800,20000,60000], false, snapshot, snapshot⟩,
  ⟨"gpt-6.2-sol", 1050000, 922000, 128000, 500000, 872000, 272000, [2000,100,2500,10000], [4000,200,5000,15000], false, snapshot, snapshot⟩,
  ⟨"gpt-6.3-astra", 1050000, 922000, 128000, 272000, 872000, 272000, [8000,400,10000,40000], [16000,800,20000,60000], false, snapshot, snapshot⟩]

@[coder_level 0] def ratesValid (xs : List Nat) : Bool :=
  match xs with
  | [plain, read, write, out] => plain > 0 && read ≤ plain && write > 0 && out > 0
  | _ => false

def valid (e : Entry) : Bool :=
  !e.id.isEmpty && e.window ≤ 100000000 && e.input + e.output ≤ e.window &&
  (e.codexDefault == 0) == (e.codexMax == 0) && e.codexDefault ≤ e.codexMax &&
  e.codexMax ≤ e.window && e.snapshot > 0 && e.checked ≤ e.snapshot &&
  (e.base.isEmpty || ratesValid e.base) && (e.threshold == 0) == e.long.isEmpty &&
  (e.long.isEmpty || (ratesValid e.long && e.threshold ≤ e.window &&
    e.long.headD 0 > e.base.headD 0))

@[coder_level 0] def unique : List Entry → Bool
  | [] => true
  | e :: rest => !(rest.any (·.id == e.id)) && unique rest

set_option maxHeartbeats 3000000 in
theorem entries_valid : (offline ++ openai).all valid = true := by decide +kernel
set_option maxHeartbeats 5000000 in
@[coder_level 0] theorem ids_unique : unique offline && unique openai := by decide +kernel
@[coder_level 0] theorem documented_only : openai.all (fun e => e.checked > 0 && !e.base.isEmpty) = true := by
  decide +kernel

def selectWindow (maximum : Nat) (choice : Option Nat) : Option Nat :=
  let n := choice.getD maximum
  if 0 < n ∧ n ≤ maximum then some n else none

theorem valid_override (maximum n : Nat) (choice : Option Nat)
    (h : selectWindow maximum choice = some n) : 0 < n ∧ n ≤ maximum := by
  simp only [selectWindow] at h
  split at h <;> simp_all

@[coder_level 0] def trigger (window green reserve usable : Nat) :=
  min (Compaction.priceLimit window reserve (some green) none) usable

@[coder_level 0] theorem trigger_safe (window green reserve usable : Nat) (h : reserve < green) :
    trigger window green reserve usable ≤ usable ∧
    trigger window green reserve usable + reserve ≤ green := by
  have hp := Compaction.before_surcharge window reserve green h
  unfold trigger
  omega

-- Project the operational Rust profiles, including optional Codex limits.
def resolution (e : Entry) : List Nat :=
  let cap := if e.input == 0 then e.window else e.input
  [e.window, e.input, e.output, e.threshold, trigger e.window e.threshold 16384 cap,
   e.codexDefault, e.codexMax, e.checked] ++ e.base ++ e.long

@[coder_level 0] def documentRow (e : Entry) : List Nat :=
  e.id.toList.map Char.toNat ++ [0, e.window,e.input,e.output,e.codexDefault,e.codexMax,e.threshold]
    ++ e.base ++ e.long

-- models.dev supplies a separate input limit even for API pages that
-- publish only the combined window and maximum output.
@[coder_level 0] def devRow (e : Entry) : List Nat :=
  e.id.toList.map Char.toNat ++ [0,e.window, e.window - e.output, e.output,e.threshold]
    ++ e.base ++ e.long

@[coder_level 0] def codexRow (e : Entry) : List Nat :=
  e.id.toList.map Char.toNat ++ [0,e.codexDefault,e.codexMax]

-- Availability codes: 0 missing, 1 fresh, 2 old, 3 future, 4 undated.
@[coder_level 0] def freshness (now lifetime stamp : Nat) : Nat :=
  if stamp = 0 then 4 else if stamp > now then 3
  else if now - stamp ≤ lifetime then 1 else 2

@[coder_level 0] theorem fresh_iff (now lifetime stamp : Nat) :
    freshness now lifetime stamp = 1 ↔
      0 < stamp ∧ stamp ≤ now ∧ now ≤ stamp + lifetime := by
  unfold freshness
  split <;> try omega
  split <;> try omega
  split <;> omega

-- Candidates are ordered by authority within each freshness class.
def selectSource (xs : List (Nat × Nat)) (fallback : Bool) : Nat × Nat :=
  match xs.find? (fun c => c.2 == 1) with
  | some x => (x.1,0)
  | none => match xs.find? (fun c => c.2 == 2) with
    | some x => (x.1,1)
    | none => (if fallback then 4 else 0,0)

theorem authoritative_first (id : Nat) (rest : List (Nat × Nat)) (fallback : Bool) :
    selectSource ((id,1) :: rest) fallback = (id,0) := by
  simp [selectSource]

theorem rejected_skipped (id state : Nat) (rest : List (Nat × Nat)) (fallback : Bool)
    (h1 : state ≠ 1) (h2 : state ≠ 2) :
    selectSource ((id,state) :: rest) fallback = selectSource rest fallback := by
  simp [selectSource,h1,h2]

theorem never_stale_when_fresh (xs : List (Nat × Nat)) (fallback : Bool)
    (h : (xs.find? (fun c => c.2 == 1)).isSome) :
    (selectSource xs fallback).2 = 0 := by
  unfold selectSource
  split <;> simp_all

@[coder_level 0] private def boundaries (ttl : Nat) : List Nat :=
  let now := 10000000
  0 :: [now - ttl, now - ttl - 1, now + 1, 0].map (freshness now ttl)

def trustCases : List (List Nat) :=
  let daily := 24 * 60 * 60
  let monthly := 30 * daily
  [daily,monthly,monthly] ::
  (boundaries daily).flatMap fun p => (boundaries monthly).flatMap fun d =>
  (boundaries monthly).flatMap fun c => [0,1].map fun f =>
    let (id,stale) := selectSource [(1,p),(2,d),(3,c)] (f == 1)
    [p,d,c,f,id,stale]

end Coder.Catalog
