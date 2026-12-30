# Review changes and use Git worktrees

[All guides](README.md)

Use `/diff` before undoing edits. To isolate a task on a new branch, start it in a linked worktree.

## Create and list worktrees

In chat, use `/git` to inspect the repository, `/git diff --staged` to
check the index, or `/worktree` to list linked checkouts. In a shell:

```sh
coder git status
coder git diff --staged
coder --worktree task/example --base HEAD --allow-bash
coder worktree list
```

The last two commands start an agent on a new branch and list checkout
paths. Alternatively, `coder worktree add task/example` creates a checkout
without starting a session. Linked checkouts live under
`$CODER_HOME/worktrees`. Trust applies to each checkout separately.
`coder git commit -m "message"` commits staged changes and
`coder git push` honors Git's push configuration. For an initial push
without tracking or push settings and with one remote and one push URL,
Coder sets the upstream to the branch of the same name. From a clean linked
checkout, `coder worktree merge` checks for conflicts and merges into
the branch currently checked out in the clean main checkout. From outside
the linked checkout, `coder worktree remove PATH` removes it and retains
the branch. Coder checks that Git still links the checkout to the original
project before resume, merge or removal. A merge stops if an incoming path
would overwrite an ignored file or replace one of its parent directories.
Coder checks for edits hidden by `assume-unchanged` or `skip-worktree`
without changing those flags. It refuses redirected worktree directories
when creating a checkout and requires the directory itself for removal.
Removal requires a clean checkout, including untracked and ignored files,
and no saved session using it as its working directory or originating
project. Move local files out and move those
sessions to trash first.

## How checkpoints work

Agent tasks share a private Git store per working directory under
`$CODER_HOME/snapshots`. This also works in ordinary folders without a
Git repository. Older per-session stores remain readable. New stores can
read committed objects from the project’s Git repository to avoid copying
them. A checkpoint that uses those objects depends on their availability.

Coder begins the checkpoint alongside the first model request. Tool calls
wait for that initial capture attempt to finish. Coder takes best-effort
snapshots, including untracked, non-ignored files. It skips
`external/`, the Coder home beneath the working directory, Git metadata,
common build caches and newly encountered files larger than 1 MiB.
The private store remembers each skipped large file by its exact path,
including newlines, so shrinking it later cannot make undo treat it as new.
Checkpoints are disabled in the filesystem root, your home and Coder home.

Coder clears a stale snapshot index lock only while holding the private
repository lock. A checkpoint command has 30 seconds to finish. After two
consecutive timeouts Coder stops taking checkpoints for the rest of the
running session.

## Review changes

`/diff` compares the files on disk with the latest checkpoint, including
edits made after the agent finished. `/diff all` starts at the earliest
remaining checkpoint. Add a file or folder to either command, such as
`/diff all src`. The summary counts every matching file and the first
400 lines of changes appear below it.

![Reviewing changed files in the terminal before choosing what to undo](screenshots/changes.png)

## Undo edits safely

`/undo` previews the latest change. Choose **Yes, restore
these files** in full-screen chat or run `/undo --yes` in a script.

Both `/undo` and `/rewind` reverse the agent’s edits one turn at a time.
Coder merges independent edits in the same text file. When changes overlap,
full-screen chat lists the conflicts and asks separately before replacing
your work. The default keeps all files. After choosing to overwrite, use
`/undo` to put back just the replaced files. Scripts cannot approve an
overwrite with `--yes`. Coder tells the model about an undo or recovery
with your next message.

A nested Git repository or an overlapping checkpoint from another session
in the same folder blocks the restore and keeps the checkpoints. Review
the diff first, since other edits made during a turn may still be included.
Undo leaves the project index and commits alone. Coder checks for paths
that would refer to the same file under the worktree's case and Unicode
rules. An ambiguous restore stops before touching files. A file rewind
with no matching changes leaves the conversation intact.

---

[Run a coding agent with Bash](agents.md) · [Resume, fork and export conversations](sessions.md) · [Diagnose connections and inspect traces](diagnostics.md)
