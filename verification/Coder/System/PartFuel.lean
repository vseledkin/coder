import Coder.System.RuntimeCut
import Coder.System.GoalMeter

/-! Two ordinary Full answers with one automatic compaction beforehand.
Each chunk returns, settles and is appended. The next measurement fits.
Fuel is counted at visit admission, independently of the turn allowance. -/
namespace Coder.System.PartFuel
open VisitBridge Activation Session

@[coder_level 1] def children (i : Nat) : Nat → List Entry
  | 0 => [⟨i,7,"chunk","complete"⟩,⟨i+1,7,"validate","ready"⟩,⟨i+2,7,"commit","saved"⟩]
  | p+1 => [⟨i,7,"chunk","available"⟩,⟨i+1,7,"admit","ready"⟩,⟨i+2,7,"send","returned"⟩,
            ⟨i+3,7,"settle","reported"⟩,⟨i+4,7,"append","valid"⟩] ++ children (i+5) p

@[coder_level 1] def compact (p : Nat) : Block :=
  ⟨root 7 "auto" "done",[⟨8,7,"measure","required"⟩,⟨9,7,"plan","ready"⟩,⟨10,7,"check","clear"⟩] ++ children 11 p⟩

@[coder_level 1] theorem singleton : (compact 1).children = summary 7 := by rfl

@[coder_level 0] def queue (p : Nat) := 25 + 5*p

@[coder_level 1] def pre (p : Nat) :=
  leaves (root 1 "open" "ready" :: (before 2).take 5) ++ [compact p] ++
    leaves ((before (7+5*p)).drop 7 |>.take 4)

@[coder_level 1] def route (p : Nat) :=
  let q := queue p
  pre p ++ leaves (root (q-7) "ask" "returned" :: after (q-6) false ++ closeView (q-1) true) ++
    prepare (q+1) false ++ leaves (root (q+12) "ask" "returned" :: after (q+13) false ++ closeView (q+18) false)

@[coder_level 1] def run (p fuel : Nat) := admit (route p) fuel

@[coder_level 1] theorem children_size (i p : Nat) : (children i p).length = 3 + 5*p := by
  induction p generalizing i with
  | zero => rfl
  | succ p ih => simp only [children,List.length_append,ih,List.length_cons,List.length_nil]; omega

@[coder_level 1] theorem pre_size (p : Nat) : ((pre p).flatMap Block.items).length = 17 + 5*p := by
  change ([root 1 "open" "ready"] ++ (before 2).take 5 ++ (compact p).items ++
    ((before (7+5*p)).drop 7).take 4).length = _
  simp only [List.length_append,compact,Block.items,List.length_cons,List.length_nil,children_size]
  change 1 + 5 + (3 + (3 + 5*p) + 1) + 4 = _
  omega

@[coder_level 2] theorem size (p n : Nat) :
    (run p n).length = min n (queue p + 19) ∧
    (run p n = (route p).flatMap Block.items ↔ queue p + 19 ≤ n) := by
  have total : ((route p).flatMap Block.items).length = queue p + 19 := by
    simp only [route,List.flatMap_append,List.length_append,pre_size]
    change 17 + 5*p + 8 + 11 + 8 = _
    unfold queue; omega
  have len := exact_length (route p) n
  rw [total] at len
  refine ⟨len,?_,fun h => full _ _ (by rw [total];exact h)⟩
  intro same
  rw [← same] at total
  unfold run at total; omega

@[coder_level 0] def child (e : Entry) := decide (e.frame = 7 ∧ e.site = "settle")

@[coder_level 1] theorem stamps (i p : Nat) :
    ((children i p).filter child).map Entry.id = (List.range p).map (fun j => i+3+5*j) := by
  induction p generalizing i with
  | zero => rfl
  | succ p ih =>
    rw [children,List.filter_append,List.map_append,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    change (i+3) :: (List.range p).map (fun j => i+5+3+5*j) = _
    congr 1
    apply List.map_congr_left;intro j _;simp;omega

@[coder_level 1] theorem quiet (i p : Nat) : asks (children i p) = [] := by
  induction p generalizing i with
  | zero => rfl
  | succ p ih => rw [children,VisitBridge.append,ih];rfl

@[coder_level 1] theorem pre_quiet (p : Nat) : asks ((pre p).flatMap Block.items) = [] := by
  simp only [pre,List.flatMap_append,VisitBridge.append]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Block.items,compact]
  change [] ++ ([] ++ asks (children 11 p)) ++ [] = _
  rw [quiet];rfl

@[coder_level 1] theorem asks_project (bs : List Block) (n : Nat) :
    asks (admit bs n) = asks ((bs.flatMap Block.items).take n) := by
  let pick := fun a : Nat × Nat × String => if a.2.1 = 0 ∧ a.2.2 = "ask" then some a.1 else none
  have h := congrArg (List.filterMap pick) (Activation.projection bs n)
  simp only [List.filterMap_map] at h
  exact h

@[coder_level 1] theorem quiet_take (xs : List Entry) (n : Nat) (h : asks xs = []) :
    asks (xs.take n) = [] := by
  have eq := congrArg asks (List.take_append_drop n xs)
  rw [VisitBridge.append,h] at eq
  exact (List.append_eq_nil_iff.mp eq).1

@[coder_level 1] def gap (p : Nat) := after (queue p-6) false ++ closeView (queue p-1) true ++
    ((prepare (queue p+1) false).flatMap Block.items)

@[coder_level 1] def finalView (p : Nat) := after (queue p+13) false ++ closeView (queue p+18) false

@[coder_level 2] theorem sends (p n : Nat) :
    asks (run p n) = (if queue p - 7 ≤ n then [queue p-7] else []) ++
      (if queue p + 12 ≤ n then [queue p+12] else []) := by
  have q : 25 ≤ queue p := by unfold queue;omega
  have layout : (route p).flatMap Block.items = (pre p).flatMap Block.items ++
      root (queue p-7) "ask" "returned" :: (gap p ++
      root (queue p+12) "ask" "returned" :: finalView p) := by
    simp only [route,List.flatMap_append,List.append_assoc]
    rfl
  have len : ((pre p).flatMap Block.items).length = queue p - 8 := by rw [pre_size];unfold queue;omega
  have distance : (gap p).length = 18 := rfl
  rw [run,asks_project,layout,List.take_append,VisitBridge.append,quiet_take _ _ (pre_quiet p),len]
  by_cases a : queue p - 7 ≤ n
  · have first : n - (queue p - 8) = (n - (queue p - 7)) + 1 := by omega
    rw [first,List.take_succ_cons,List.take_append]
    have cons (m : Nat) (xs : List Entry) : asks (root m "ask" "returned" :: xs) = m :: asks xs := rfl
    rw [cons,VisitBridge.append,quiet_take _ _ (show asks (gap p) = [] from rfl),distance]
    by_cases b : queue p + 12 ≤ n
    · have second : n - (queue p - 7) - 18 = n - (queue p+12) + 1 := by omega
      rw [second,List.take_succ_cons,cons,quiet_take _ _ (show asks (finalView p) = [] from rfl)]
      simp [a,b]
    · rw [show n - (queue p - 7) - 18 = 0 by omega];simp [a,b,asks]
  · rw [show n - (queue p-8) = 0 by omega]
    simp [a,show ¬ queue p + 12 ≤ n by omega,asks]

end Coder.System.PartFuel
