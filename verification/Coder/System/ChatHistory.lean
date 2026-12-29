import Coder.System.ChatAttempts

namespace Coder.System.ChatAttempts

@[coder_level 2] abbrev Trace (n k : Nat) := Execution (system n k) (fun l => [l])

variable {s t : State} {l : Line} {n k : Nat} {xs : List Line}

@[coder_level 1] def owner (s : State) := s.first.getD s.key

-- If the next attempt may proceed, both an ordinary retry and
-- an options fallback must carry the same authority. Refusal has no peer or successor.
@[coder_level 3] theorem direction (hit : Step n s l t) :
    t.stopped = true ∨ ∃ p, l.peer = some p ∧ t.key = p.barrier.after ∧
    ((l.retry = true ∧ t.options = s.options ∧ owner t = p.key ∧ t.left+1 = s.left) ∨
     (p.barrier.reply = .unsupported ∧ s.options = true ∧ t.options = false ∧
       t.first = some p.key ∧ t.left = n)) := by
  obtain ⟨live,b,h⟩ := hit
  unfold attempt at h
  split at h
  · cases hr : b.reply <;> simp only [send,hr,retry_iff,fallback_iff] at h
    all_goals
      repeat' split at h
      all_goals cases h; simp [owner,hr,live] <;> first | assumption | omega
  · cases h; exact .inl rfl

@[coder_level 2] theorem closed (path : Trace n k s xs t) (off : s.stopped = true) : xs = [] := by
  cases path with
  | nil => rfl
  | cons hit => exact absurd (hit.1.symm.trans off) (by decide)

@[coder_level 3] theorem bound (path : Trace n k s xs t) (valid : Valid n s) :
    xs.length + fuel n t ≤ fuel n s := by
  induction path with
  | nil => simp
  | @cons s e t xs u hit tail ih =>
    obtain ⟨_,v,less⟩ := preserve valid hit
    have rest := ih v
    simp only [List.singleton_append,List.length_cons]; omega

@[coder_level 3] theorem matches_owner (ok : Allowed s l) {p : Post} (posted : l.peer = some p) :
    p.key = owner s := by
  have perm := ok.2.2
  rw [posted] at perm
  obtain ⟨key,choice,_⟩ := perm
  rcases choice with off|on
  · simp [owner,off,key]
  · simp [owner,on]

-- The next key sample may change, but cannot change the guard. Only a
-- new outer call, outside this execution, may choose a new key.
@[coder_level 3] theorem carry (valid : Valid n s) (hit : Step n s l t)
    (live : t.stopped = false) : owner t = owner s ∧ (s.options = false → t.options = false) := by
  rcases direction hit with off|⟨p,peer,_,move⟩
  · rw [live] at off; contradiction
  have same := matches_owner (preserve valid hit).1 peer
  rcases move with ⟨_,mode,pin,_⟩|⟨_,_,mode,pin,_⟩
  · exact ⟨pin.trans same,fun h => mode.trans h⟩
  · exact ⟨by simp [owner,pin]; exact same,fun _ => mode⟩

@[coder_level 3] theorem fixed (path : Trace n k s xs t) (valid : Valid n s) :
    ∀ a ∈ xs, (s.options = false → a.options = false) ∧
      ∀ p, a.peer = some p → p.key = owner s := by
  induction path with
  | nil => simp
  | @cons s l t xs u hit tail ih =>
    obtain ⟨allowed,v,_⟩ := preserve valid hit
    intro a mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨fun h => allowed.2.1.trans h,fun _ post => matches_owner allowed post⟩
    cases off : t.stopped with
    | true => rw [closed tail off] at later; contradiction
    | false =>
      obtain ⟨pin,down⟩ := carry valid hit off
      obtain ⟨stable,rest⟩ := ih v a later
      exact ⟨fun h => stable (down h),fun p h => (rest p h).trans pin⟩

@[coder_level 3] theorem no_mix (path : Trace n k (start n k) xs t) :
    ∀ p ∈ xs.filterMap Line.peer, p.key = k := by
  intro p mem
  obtain ⟨a,ma,seen⟩ := List.mem_filterMap.mp mem
  exact (fixed path ((safe n k).initial _ rfl) a ma).2 p seen

-- Trace records are attempt slots, not evidence of physical sends. A
-- single unposted slot, if present, must be the last and cannot retry.
@[coder_level 3] theorem balance (path : Trace n k s xs t) (valid : Valid n s) :
    (xs.filterMap Line.peer).length = xs.length ∨
      ((xs.filterMap Line.peer).length + 1 = xs.length ∧ t.stopped = true ∧
       ∃ last, xs.getLast? = some last ∧ last.peer = none ∧ last.retry = false) := by
  induction path with
  | nil => exact .inl rfl
  | @cons s l t xs u hit tail ih =>
    obtain ⟨allowed,v,_⟩ := preserve valid hit
    cases h : l.peer with
    | none =>
      have stop : t.stopped = true := by
        rcases direction hit with off|⟨_,post,_⟩
        · exact off
        · rw [h] at post; contradiction
      have no := allowed.2.2
      rw [h] at no
      have empty := closed tail stop
      subst xs; cases tail
      simp [h,stop,no.1]
    | some p =>
      rcases ih v with full|⟨missing,stop,last,eq,none,no⟩
      · left; simp [h,full]
      · right
        refine ⟨by simp [h,missing],stop,last,?_,none,no⟩
        cases xs with
        | nil => contradiction
        | cons => exact eq

-- The recorded line after a live options cut is the effect of restarting
-- with the *posted* key and the selection observed after the barrier.
-- Neither the fresh allowance nor a mismatch refusal is assumed.
@[coder_level 3] theorem bridge {p : Post} {m : Line} {u : State}
    (v : Valid n s) (first : Step n s l t) (peer : l.peer = some p)
    (error : p.barrier.reply = .unsupported) (second : Step n t m u) :
    let cfg : RequestPin.Chat := {unsupported := true, hasOptions := s.options}
    let prior : RequestPin.State := ⟨some (.key p.key),false⟩
    let fresh : RequestPin.Sample := ⟨some (.key p.barrier.after),none⟩
    m.options = false ∧ t.left = n ∧
    RequestPin.restart n cfg (prior,s.left) fresh = (true,some
      ((⟨prior.pin,m.peer.isNone⟩,t.left),match m.peer with
        | none => .refuse .changed
        | some q => .dispatch (.key q.key) (some q.key))) := by
  obtain ⟨auth,valid,_⟩ := preserve v first
  rcases direction first with off|⟨q,seen,key,move⟩
  · exact absurd (second.1.symm.trans off) (by decide)
  have eq := Option.some.inj (seen.symm.trans peer)
  subst q
  rcases move with ⟨retry,_⟩|⟨_,before,after,pinned,funds⟩
  · have ok := auth.2.2
    rw [peer] at ok
    have server := (ok.2.2.mp retry).1
    rw [error] at server; contradiction
  obtain ⟨_,body,perm⟩ := (preserve valid second).1
  refine ⟨body.trans after,funds,(RequestPin.restarted ..).mpr ⟨funds,(RequestPin.reset ..).mpr
    ⟨by simp [RequestPin.guard,before],rfl,rfl,?_⟩⟩⟩
  rw [pinned,key] at perm
  cases posted : m.peer with
  | none =>
    simp [posted] at perm
    exact RequestPin.changed rfl rfl rfl (by simpa using perm.2)
  | some q =>
    simp [posted] at perm
    exact RequestPin.dispatch.mpr ⟨rfl,by simp [perm.1],.inr (by simp [perm.2.1]),rfl,
      by simp [perm.2.1]⟩

end Coder.System.ChatAttempts
