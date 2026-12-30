# One live decision per policy: Rust duplicate removal

[Runner](../context_once.rs) · `gpt-6.3-astra` · Codex sign-in · low reasoning · Bash disabled.
One observation per policy in the order shown. Each trace verified two **local fixture**
exchanges and one real decision, with no cache hits. The fixture supplies the
requirements and a repeated failure log as user messages, with prewritten
assistant replies and memory notes. Its construction is excluded from these numbers.
The scored question requires both a patch choice and the output for a new list
of integers. No generated code runs. These are not official HumanEval scores.

| Policy | Correct | Input | Output | API-equivalent USD | Provider seconds | Wall seconds |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| full | true | 2246 | 13 | 0.018488 | 1.829 | 1.875 |
| marked | true | 263 | 27 | 0.003184 | 2.034 | 2.08 |
| rolling | true | 263 | 35 | 0.003504 | 1.973 | 2.02 |
| hybrid | true | 2348 | 28 | 0.019904 | 2.619 | 2.668 |
| selective | true | 262 | 13 | 0.002616 | 1.683 | 1.73 |

Selective was cheapest on this particular decision. It kept the short initial
requirement, compressed the verbose log and did not request another note on the
short final question. Hybrid retained the entire user-supplied log. A tool result
would not be pinned like a user message. Elapsed-time differences from a single
sample are not reliable speed rankings. The USD figures are estimates, not a
subscription invoice. This does not measure the cost or fidelity of generating
prior memory on a real multi-turn task.

```sh
./scripts/mbx-cargo build --locked --release --bin coder --example context_once
./target/release/examples/context_once --coder ./target/release/coder --model gpt-6.3-astra
```

Default is a dry run. Add `--live` only to authorize **five** new Codex requests.
Use `./target/release/coder trace --task DIRECTORY/selective --request 3` to inspect
the final input locally. The directory printed by the runner contains private
trial data; do not publish it.
