import Coder.System.Slice

/-! What data do we actually need after losing the live job? `Disk` alone
omits pending usage. The missing record below retains a billing stamp,
generation and normalized usage under the saved billing basis, but no
requested goal update. This is a logical projection, not a JSON codec. -/
namespace Coder.System.Image
open Session Recovery

@[coder_level 1] structure Pending where
  generation : Nat
  stamp : Nat
  counts : Option Pricing.Counts
  output : Option Nat
  charge : Option Nat
  quote : Option Nat
  readsMeasured : Bool

@[coder_level 0] def capture (j : Job) : Pending :=
  ⟨j.base.generation,j.stamp,j.receipt.counts,j.receipt.output,j.receipt.charge,
    j.receipt.quote,j.receipt.readsMeasured⟩

-- No live source or cut argument. The transcript is the persisted one.
@[coder_level 2] def load (c : Config) (d : Disk) (p : Pending) : Disk :=
  let r : Receipt := ⟨p.counts,p.output,p.charge,.progress,p.quote,p.readsMeasured⟩
  let base := {d.transcript with generation := p.generation}
  reopen ⟨c,d.session,r,p.stamp,base⟩ d

-- When the transcript generation has moved, no usage post or merge is
-- possible. Receipt repair and parking are still required.
@[coder_level 2] theorem stale (c : Config) (d : Disk) (p : Pending)
    (old : d.transcript.generation ≠ p.generation) :
    load c d p = {repair d with pending := false, session := park d.session} := by
  simp [load,reopen,repair,old]

@[coder_level 2] theorem current (j : Job) (d : Disk) (same : d.transcript = j.base) :
    load j.config d (capture j) = reopen j d := by
  simp [load,capture,same,reopen,commit,reply,merge,tail]

@[coder_level 2] theorem sufficient (j : Job) (k : Cut) :
    load j.config (interrupt j k) (capture j) = settled j k := by
  rw [← normalize]
  by_cases same : (interrupt j k).transcript = j.base
  · exact current j _ same
  have old : (interrupt j k).transcript.generation ≠ j.base.generation := by
    cases k <;> simp [interrupt,commit,merge,repair,Journal.recovered_prefix,tail] at same ⊢
  rw [stale _ _ _ old]
  simp [reopen,repair,old]

@[coder_level 2] theorem closed (j : Job) (k : Cut) (p : Pending) :
    load j.config (settled j k) p = settled j k := by
  have idle (d : Disk) (h : d.pending = false) : load j.config d p = reopen j d := by
    simp [load,reopen,repair,h]
  exact (idle _ rfl).trans (idempotent j k)

@[coder_level 2] theorem unique {a b : Job} {k l : Cut} (owner : a.config = b.config)
    (disk : interrupt a k = interrupt b l) (record : capture a = capture b) :
    settled a k = settled b l := by
  rw [← sufficient a k,← sufficient b l,owner,disk,record]

-- Relate the new loader to EVERY allowed recovery edge, not just the
-- canonical fixture. An equal generation and stamp are insufficient
-- without the saved usage; the caller supplies the whole pending record.
@[coder_level 3] theorem recover (c : Config) {j k d q} (reach : Reachable (Slice.system c) (.down j k d))
    (hit : Slice.Step c (.down j k d) .recover q) :
    let t := load c d (capture j)
    q = .stopped j k t ∧ Durable j t ∧ Balanced t.session ∧
    ∀ p, load c t p = t := by
  have valid : Slice.Valid c (.down j k d) := (Slice.safe_slice c).reachable reach
  cases hit
  obtain ⟨⟨rfl,h,owed⟩,rfl⟩ := valid
  have durable := Recovery.durable j k h.1 owed
  have balanced := Recovery.balanced j k h.1 owed
  rw [normalize] at durable balanced
  simp only [sufficient,normalize]
  exact ⟨trivial,durable,balanced,closed j k⟩

end Coder.System.Image
