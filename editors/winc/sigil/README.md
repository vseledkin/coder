# Sigil for Winc

Language support for [Sigil](../../../doc-for-human/sigil.md) agent graphs (`.sgl`) in
[Winc](https://github.com/DEEIX-AI/Winc) 0.3.1030 or later, on macOS and Linux.

- Highlighting, `//` comments, indentation and bracket pairs
- Snippets: `sigil`, `agent`, `input`, `output`, `node`, `edge`, `when`, `success`
- **Check** on the toolbar, in the editor menu, with `ctrl+alt+n` and after each save.
  It runs `coder program check` offline and marks the first error in the file.

## Connect it to Winc

1. In the Coder checkout, run `make build`. The program is `target/mbx/dev/debug/coder`.
2. In `~/Library/Application Support/winc/config.json`, add the absolute path of this folder:

   ```json
   { "plugins": { "enabled": true, "dev": ["/path/to/coder/editors/winc/sigil"] } }
   ```

   Winc reads the plugin from here and reloads it when a file changes. To install a copy
   instead, use **Settings › Plugins › Add Plugin** and select this folder.
3. In **Settings › Plugins**, turn on Sigil and approve `scripts/check.sh`.
4. In the Sigil settings, set **Coder program** to the program from step 1. Leave it empty
   once the `coder` on your `PATH` has the `program` command.

Coder releases without that command would treat a check as a chat prompt and send a paid
request. `check.sh` looks for the command first and stops with a message if it is missing.

## Test

```sh
editors/winc/test.sh target/mbx/dev/debug/coder
```

This checks the manifest with Winc, compares the grammar's keywords with the parser and
runs the checker on the fixtures in `benchmarks/sigil`. It makes no model requests.

## Limits

Sigil reports one error at a time. `brief.sgl` is highlighted, but its check fails because the
offline subset does not support the Teams schemas. There is no completion of node types or
ports, go to definition or formatter.
