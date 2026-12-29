import Coder.System.RecorderReplay

/-! The test inventory checks names; the writer checks raw registrations.
Connect them only for an exact projection of the raw plan, in a fresh
root used solely by this writer. A name match alone cannot certify bytes. -/
namespace Coder.System.Custody
open ReceiptWriter

@[coder_level 0] abbrev Table := List (String × String)

-- Even two different alphabetic stems can collide on a case-insensitive
-- volume. Suite checks the following stronger condition on the real plan.
@[coder_level 0] def key (s : String) := s.toList.map Char.toLower

@[coder_level 1] def distinct (ids : List String) : Bool :=
  decide (ids.map key).Nodup

@[coder_level 1] theorem no_alias {ids : List String} (pass : distinct ids = true) :
    ids.Pairwise (fun a b => key a ≠ key b) ∧ ids.Nodup := by
  have h : (ids.map key).Nodup := of_decide_eq_true pass
  have p := List.pairwise_map.mp h
  exact ⟨p,p.imp fun neq eq => neq (congrArg key eq)⟩

@[coder_level 1] theorem examples :
    distinct ["Sample", "sample"] = false ∧ distinct ["x", "x"] = false ∧
    distinct ["sample", "other"] = true := by decide

@[coder_invariant, coder_level 2] def Checked (p : Plan) (t : Table) : Prop :=
  (t.map Prod.snd).Nodup ∧ ∀ who id, Owns p who (file id) ↔ (who,id) ∈ t

@[coder_level 1] theorem single {t : Table} {a b id : String}
    (ok : (t.map Prod.snd).Nodup) (x : (a,id) ∈ t) (y : (b,id) ∈ t) : a = b := by
  induction t with
  | nil => contradiction
  | cons z t ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp ok
    rcases List.mem_cons.mp x with rfl | hx <;> rcases List.mem_cons.mp y with eq | hy
    · exact (congrArg Prod.fst eq).symm
    · exact False.elim (fresh (List.mem_map.mpr ⟨_,hy,rfl⟩))
    · subst z; exact False.elim (fresh (List.mem_map.mpr ⟨_,hx,rfl⟩))
    · exact ih rest hx hy

-- Require the creator to have finished successfully, not just left a name.
@[coder_invariant, coder_level 2] def Published (d : Dir) (id : String) (bytes : Bytes) : Prop :=
  ∃ who, d (file id) = some ⟨⟨who,bytes,none⟩,true⟩

@[coder_level 3] theorem provenance {p : Plan} {t : Table} {who id : String}
    {bytes : Bytes} {xs : List Event} (checked : Checked p t) (entry : (who,id) ∈ t)
    (done : Published (run p empty xs) id bytes) :
    (∃ before e after r, xs = before ++ e :: after ∧ request e = some r ∧
      r.enabled ∧ r.owner = who ∧ r.name = file id ∧ r.encoded = some bytes ∧
      r.io = .ok ∧ run p empty before (file id) = none) ∧
    ∀ later, run p empty (xs ++ later) (file id) = some ⟨⟨who,bytes,none⟩,true⟩ := by
  obtain ⟨owner,hit⟩ := done
  have known := (safe p xs _ _ hit).1
  have same : owner = who := single checked.1 ((checked.2 owner id).mp known) entry
  subst owner
  obtain ⟨before,e,after,r,eq,req,name,⟨on,_,bound,encoded,io⟩,free,_⟩ :=
    origin (d := empty) rfl hit
  refine ⟨⟨_,_,_,_,eq,req,on,bound.symm,name,encoded,io,free⟩,?_⟩
  intro later
  rw [run,List.foldl_append]
  exact immutable p later hit

@[coder_level 3] theorem produce {p : Plan} {t : Table} {who id : String}
    (checked : Checked p t) (entry : (who,id) ∈ t) (bytes : Bytes) (later : List Event) :
    Published (run p empty (.write ⟨who,file id,some bytes,.ok,true⟩ :: later)) id bytes := by
  exact ⟨who,first_write (r := ⟨who,file id,some bytes,.ok,true⟩) (w := ⟨who,bytes,none⟩)
    ⟨rfl,(checked.2 who id).mpr entry,rfl,rfl,rfl⟩ (d := empty) rfl later⟩

@[coder_level 3] theorem foreign {p : Plan} {t : Table} {who id : String}
    (checked : Checked p t) (entry : (who,id) ∈ t) (d : Dir) (r : Request)
    (active : r.enabled) (target : r.name = file id) (other : r.owner ≠ who) :
    write p d r = ⟨.invalid,d⟩ := by
  apply invalid active
  rw [target,checked.2]
  exact fun h => other (single checked.1 h entry)

-- An injected write failure can leave the expected path but a
-- strict prefix of the payload. A retry cannot complete it.
@[coder_level 3] theorem names_insufficient {p : Plan} {who id : String}
    (owns : Owns p who (file id)) (bytes : Bytes) (n : Nat) (short : n < bytes.length)
    (later : List Event) :
    let r : Request := ⟨who,file id,some bytes,.writeError n,true⟩
    let d := run p empty (.write r :: later)
    (write p empty r).verdict = .writeError ∧
    (d r.name).map (fun s => s.claim.payload) = some (bytes.take n) ∧
    bytes.take n ≠ bytes ∧
    ¬ Published d id bytes ∧
    write p d {r with io := .ok} = ⟨.existsAlready,d⟩ := by
  intro r d
  let w : Claim := ⟨who,bytes,some n⟩
  have offer : Proposes p r w := ⟨rfl,owns,rfl,rfl,rfl⟩
  obtain ⟨failed,atName,payload⟩ := abandoned offer (d := empty) rfl
    (n := n) rfl later
  change d (file id) = some ⟨w,true⟩ at atName
  refine ⟨failed,?_,?_,?_,duplicate rfl owns rfl atName true⟩
  · change (d (file id)).map _ = _
    rw [atName]; exact congrArg some payload
  · intro eq; have h := congrArg List.length eq
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt short)] at h
    exact (Nat.ne_of_lt short) h
  · rintro ⟨_,h⟩; simp [atName,w] at h

end Coder.System.Custody
