import Coder.System.Levels
/- A cursor is opaque. Its number represents identity, never lexical order.
   A page supplies named tools in wire order, or fails to supply an array. -/
namespace Coder.Pagination

@[coder_level 0] def limit := 50

@[coder_level 0] inductive Cursor | absent | empty | key (id : Nat) | invalid
@[coder_level 0] inductive Page | malformed | data (tools : List Nat) (cursor : Cursor)
@[coder_level 0] inductive Failure | malformed | invalid | repeated | exhausted
@[coder_level 0] inductive Action | finish | advance | reject (reason : Failure)
@[coder_level 0] inductive Branch | absent | empty | fresh | seen | invalid

def classify (seen : List Nat) : Cursor → Branch
  | .absent => .absent
  | .empty => .empty
  | .key id => if seen.contains id then .seen else .fresh
  | .invalid => .invalid

def policy : Branch → Action
  | .absent | .empty => .finish
  | .fresh => .advance
  | .seen => .reject .repeated
  | .invalid => .reject .invalid

@[coder_level 0] abbrev Result := Except Failure (List Nat)

/-- Track how many requests were made, including the last failed page. -/
@[coder_level 2] def run : Nat → List Nat → List Nat → List Page → Nat × Result
  | 0, _, _, _ => (0, .error .exhausted)
  | _+1, _, _, [] => (0, .error .malformed)
  | _+1, _, _, .malformed :: _ => (1, .error .malformed)
  | n+1, seen, acc, .data items cursor :: rest =>
    match policy (classify seen cursor) with
    | .finish => (1, .ok (acc ++ items))
    | .reject why => (1, .error why)
    | .advance =>
      match cursor with
      | .key id =>
        let (count, result) := run n (id :: seen) (acc ++ items) rest
        (count + 1, result)
      | _ => (1, .error .invalid)

@[coder_level 2] theorem bounded (n : Nat) (seen acc : List Nat) (pages : List Page) :
    (run n seen acc pages).1 ≤ n := by
  induction n generalizing seen acc pages with
  | zero => simp [run]
  | succ n ih =>
    cases pages with
    | nil => simp [run]
    | cons page rest =>
      cases page with
      | malformed => simp [run]
      | data items cursor =>
        cases cursor <;> simp [run, classify, policy]
        split <;> simp [ih]

theorem malformed (n : Nat) (seen acc : List Nat) (rest : List Page) :
    run (n+1) seen acc (.malformed :: rest) = (1, .error .malformed) := rfl

theorem cycle (n id : Nat) (seen acc items : List Nat) (rest : List Page)
    (h : id ∈ seen) :
    run (n+1) seen acc (.data items (.key id) :: rest) = (1, .error .repeated) := by
  simp [run, classify, policy, h]

theorem last_allowed (seen acc items : List Nat) (rest : List Page) :
    run 1 seen acc (.data items .absent :: rest) = (1, .ok (acc ++ items)) := rfl

@[coder_level 2] theorem no_overrun (id : Nat) (seen acc items : List Nat) (rest : List Page)
    (fresh : id ∉ seen) :
    run 1 seen acc (.data items (.key id) :: rest) = (1, .error .exhausted) := by
  simp [run, classify, policy, fresh]

-- A successful result certifies a finite sequence of fresh cursors
-- ending at a real final page. The tail after that page is irrelevant.
@[coder_level 2] inductive Complete : List Nat → List Page → List Nat → Prop
  | last (seen items rest) (c : Cursor) (endOfList : c = .absent ∨ c = .empty) :
      Complete seen (.data items c :: rest) items
  | more (seen items rest suffix id) (fresh : id ∉ seen)
      (later : Complete (id :: seen) rest suffix) :
      Complete seen (.data items (.key id) :: rest) (items ++ suffix)

@[coder_level 2] theorem complete (n : Nat) (seen acc : List Nat) (pages : List Page) (tools : List Nat)
    (success : (run n seen acc pages).2 = .ok tools) :
    ∃ suffix, Complete seen pages suffix ∧ tools = acc ++ suffix := by
  induction n generalizing seen acc pages with
  | zero => simp [run] at success
  | succ n ih =>
    cases pages with
    | nil => simp [run] at success
    | cons page rest =>
      cases page with
      | malformed => simp [run] at success
      | data items cursor =>
        cases cursor with
        | absent => exact ⟨items, .last _ _ _ _ (.inl rfl), (Except.ok.inj success).symm⟩
        | empty => exact ⟨items, .last _ _ _ _ (.inr rfl), (Except.ok.inj success).symm⟩
        | invalid => simp [run, classify, policy] at success
        | key id =>
          by_cases h : id ∈ seen
          · simp [cycle _ _ _ _ _ _ h] at success
          · simp [run, classify, policy, h] at success
            obtain ⟨xs, ok, eq⟩ := ih (id :: seen) (acc ++ items) rest success
            exact ⟨items ++ xs, .more _ _ _ _ _ h ok, eq.trans (List.append_assoc ..)⟩

@[coder_level 0] def casesToRun : List (List Page) :=
  let first := Page.data [1] (.key 1)
  let many := (List.range 49).map fun n => Page.data [n+1] (.key (n+1))
  let empty := Page.data [] .absent
  let bad := Page.data [2] .invalid
  [[empty], [first, empty], [first,.data [2] .empty],
   [.data [] (.key 1), .data [2] .absent], many ++ [.data [50] .absent],
   [first, .data [2] (.key 2), first], [.data [1] .invalid],
   [first, bad], [first, bad], [.malformed]] ++
  List.replicate 4 [first, .malformed] ++
  [Page.data [50] (.key 50), .data [50] (.key 1), .malformed].map fun last =>
    many ++ [last, .data [51] .absent]

@[coder_level 2] def observed := casesToRun.zipIdx.map fun (pages, i) =>
  let (count,result) := run limit [] [] pages
  i :: count :: match result with
    | .ok names => 0 :: names
    | .error .malformed => [1]
    | .error .invalid => [2]
    | .error .repeated => [3]
    | .error .exhausted => [4]

@[coder_level 0] def Branch.rust : Branch → String
  | .absent => "Value::Null"
  | .empty => "Value::String(s) if s.is_empty()"
  | .fresh => "Value::String(s) if cursors.insert(s.clone())"
  | .seen => "Value::String(_)"
  | .invalid => "_"

@[coder_level 0] def Action.rust : Action → String
  | .finish => "return Ok(found)"
  | .advance => "params = json!({\"cursor\":s})"
  | .reject .repeated => "bail!(\"Repeated tools/list cursor\")"
  | .reject _ => "bail!(\"Invalid tools/list cursor\")"

@[coder_level 0] def source :=
  let branches := [Branch.absent,.empty,.fresh,.seen,.invalid]
  "//! Publish a tool list only after a complete final page.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\n" ++
  "use super::{Rpc, field};\nuse anyhow::{Result, bail};\n" ++
  "use serde_json::{Value, json};\nuse std::collections::HashSet;\n\n" ++
  "const MAX_PAGES: usize = " ++ toString limit ++ ";\n\n" ++
  "impl Rpc<'_> {\n    pub(super) fn tools(&mut self) -> Result<Vec<Value>> {\n" ++
  "        let mut found = Vec::new();\n        let mut cursors = HashSet::new();\n" ++
  "        let mut params = Value::Null;\n        for _ in 0..MAX_PAGES {\n" ++
  "            let mut page = self.request(\"tools/list\", params)?;\n" ++
  "            let Some(Value::Array(items)) = page.get_mut(\"tools\").map(Value::take) else {\n" ++
  "                bail!(\"Invalid tools/list page: expected a tools array\");\n            };\n" ++
  "            found.extend(items.into_iter().filter(|t| field(t, \"name\").is_some()));\n" ++
  "            match &page[\"nextCursor\"] {\n" ++
  String.join (branches.map fun b => "                " ++ b.rust ++ " => " ++
    (policy b).rust ++ ",\n") ++ "            }\n        }\n" ++
  "        bail!(\"Incomplete tools list after {MAX_PAGES} pages\")\n    }\n}\n"

end Coder.Pagination
