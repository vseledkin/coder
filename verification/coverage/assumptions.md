# 01.4 — Profile trust register (assumptions-v1)

[assumptions.tsv](assumptions.tsv) extends the **Assumption register for the
foreground profile** in `verification/system.md` (A1–A7). It describes the
conditions under which a claim can be used, not extra Lean axioms or a new
support decision. The profile review includes local permission, feed, delegated agent,
gateway, helper and Copilot recovery SDK decisions. The integrated
`profiles.tsv` digest (SHA-256) is
`f13af76919c4c6c4bce6f2aeb3350f189977a129e268f5c67acf7d7129f0f6c6`.

## Reading a claim

1. Look up the exact profile ID, status, selection, outcome and source ranges
   in `profiles.tsv`. Split `assumptions` on commas. Each token joins to one
   `scope=profile` row by `key`. Its `profiles` field lists the exact reverse
   links, sorted by ID. There are 22 such keys and 587 links across 312 rows,
   including rejected and unreviewed rows. These are direct annotations, not
   a transitive dependency analysis. Follow other boundaries actually entered.
2. Consider all 12 `scope=global` rows (`profiles=*`) for **every** profile,
   applying each only when `applies` holds. A parser rejection need not reach a
   network, and a source review is not a Lean theorem. `rust` concerns executable
   semantics; `toolchain` concerns build operations. `store` covers private data
   and identity; `locks` and `durability` cover separate OS guarantees.
   `services` concerns third-party behavior; `service` is the inference route.
3. `foreground` cites the original A-IDs extended by this boundary, not a claim
   that the original proof covers the listed profiles. `claims` names affected
   [whole-system plan](../../doc-for-agent/backlog/lean-system-plan.md) item IDs, including **open** obligations. The exact
   local claims are the joined profile outcomes. Neither link promotes a profile
   or proves that any combination of rows is reachable.
4. `assumed` states the premise; `observed` records source facts or the scope
   of existing observations; `enforced` names specific guards or checks and
   where they apply. `gap` limits the inference and identifies follow-up work.
   No new runtime observations, builds, proofs, device or external checks were
   performed. A test name is not a passing result.

For example, `sigil.goal` directly joins `store,service`. A continuation claim
also needs the mapping from logical tickets to live hosts (`identity`); a
spending claim needs `reports`, not merely a working endpoint. Reopening needs
`locks` and `durability`. Neither controller's completion status establishes
success (`judgment`). A pending call is compatible with foreground safety;
only a progress claim needs eventual scheduling and suitable service behavior.
`release.review` joins `trust,apple,ci`: simulated trust decisions in
`releaseGate` cannot establish real provenance or authorize publication.

## Evidence and integration checks

UTF-8, one header, literal tabs, no quoting. Lists are comma-separated except
`anchors` (semicolon-separated checkout-relative `path:first-last`, inclusive,
1-based, or `test:first..last` for an inclusive range of registered test IDs;
use `test:id` for one). Test anchors resolve by the full second token of
`verification/rust-tests.txt`, never by line number. The checker hashes the
whole resolved range, including receipt names and any intervening entries.
Moving the range intact preserves its identity; missing, ambiguous, reversed
or shortened ranges fail resolution or the reviewed digest. Receipts are
independent links: a related receipt need not occur in a cited range.
`-` means no direct foreground mapping or no named Rust test receipt,
only in `foreground` or `receipts`. Each CLI receipt is the third token of a unique
`verification/rust-tests.txt` entry; resolve the second token for its test ID.
The two `sigil-runtime` library receipt owners are pinned separately in
`Suite.lean`, `ProofIndex.lean` and the coverage checks.
Where present, join **all** matching rows in `verification/system-contracts.tsv`
for symbol, theorem and scope limits. Other observations (`sigilLoopback`,
`releaseGate`, `installPlan`) are separately registered by `verification/check.sh`,
not Rust test receipts, and are cited via anchors. A nearby receipt challenges
only part of a boundary, not all linked outcomes.

`make coverage-matrix` verifies these joins and the reviewed source excerpts. The full conformance run uses its own indexes. [The boundary checker](boundaries.py) rejects changes to trusted excerpts, producer mappings and the [resource graph](resources.md), including swapped receipts and dropped rejected or unreviewed profiles. For an intentional change compare `python3 -B verification/coverage/boundaries.py --summary` against `boundaries.tsv`. Review affected records, source ranges and the dependency cycles before updating pins. These checks detect drift, not the truth of a premise.
