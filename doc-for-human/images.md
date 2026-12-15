# Attach screenshots and paste text

[All guides](README.md)

Drop a screenshot into the draft, press Ctrl+V to paste a clipboard image, or type `Explain @"my screenshot.png"`. Review the attachment before pressing Enter.

## What the provider receives

**Interactive chat sends existing local image files mentioned in your
message to the provider.** This includes typed or pasted prose like
`explain shot.png`, quoted filenames, shell-escaped spaces, and explicit
references like `@"my picture.jpg"`. PNG, JPEG, WebP and GIF images up to
4 MB are supported by default. Set `image_max_bytes` in `config.json`
to change the attachment limit for new sessions. The limit also applies to
image drops and ACP prompts. Coder keeps each attachment number reserved
after a deletion or rewind. A missing image leaves a gap in replay.
If two files share a number and a legacy message supplies no filename,
Coder omits the ambiguous attachment. Headless
`-p` and ACP text do not scan local paths. Editors can send ACP image blocks.
An unquoted name can end with sentence punctuation. For example,
`explain shot.png.` attaches `shot.png`. A longer name like `shot.png.bak`
or `@shot.png?width=200` leaves that image out.

## Drop one or more files

In full-screen chat, drop an image or a space-separated group of image paths
into the draft. The draft shows `explain @[Image #1] here`. Ctrl+O reveals the
underlying `@"…"` reference. Coder captures the bytes at drop time, including
when the model is busy. Replacing or removing the file before
pressing Enter leaves the captured image intact. The `@` file picker keeps
the original spelling of filenames containing quotes, backslashes, Unicode,
tabs or line breaks. It displays tabs and line breaks as `\t` and `\n`
in the menu. Tab keeps the picker open inside folders containing spaces,
quotes or a literal `@`. Slash commands rank exact and prefix matches
before substring matches. Enter fills a substring match for review and
keeps existing arguments when you edit the command name.

Some terminals deliver a drop as several bursts of ordinary keys.
For an absolute path, a space or Enter finishes the drop. You can keep
typing in the same burst. Coder waits for that boundary because a name
ending in `.png` may continue in the next read. A URL containing a local
path stays text.

After saving an interactive message, Coder shows each attached image's
name and size beneath the message. The size comes from the captured bytes,
so replacing the file after a drop cannot change it. The confirmation stays
in the live terminal and adds no text to the provider request.

## Resolve typed and pasted paths

For paths typed into a message or mentioned in pasted prose, Coder reads
the file at send time. You can use `@"Screen Shot.png"`, `@'Screen Shot.png'`
or `@Screen\ Shot.png`. Coder tries a literal
filename first, then checks for a regular or narrow no-break space before
AM or PM in macOS screenshot names. On Linux, Coder can use `wslpath`
to resolve absolute Windows drive and UNC paths. Multiple references
to the same resolved file attach it once per message. If the provider rejects image data, Coder replaces the image
parts in the current conversation with explanatory text and retries.
The original files stay in the session.

## Paste from the clipboard

Ctrl+V reads a clipboard PNG. On macOS, Coder also converts TIFF using
`sips`. Linux uses wl-paste or xclip. Coder removes the temporary file
after capture and keeps the image with the draft. When you send it, the
session stores the image and its `[Image #1]` marker. Up and Ctrl+R omit
clipboard markers from submitted prompts and keep dropped file paths.
Press Down to return to a draft with its pending images.

## Review a large paste

Pastes longer than 1,500 characters or 20 lines collapse into a numbered
label. Identical pastes have separate numbers that follow each insertion
through edits, undo and queue withdrawal. Numbering restarts when you
switch conversations. Ctrl+O expands
the labels, and Ctrl+G opens the full draft. A folded block starting with
`!` or `/` goes to the model as message text. Ctrl+O preserves that choice.
To run a long command, type `!` first and then paste the command. A leading
`!!` always stays visible in private shell mode and requires Bash permission.
Short command pastes keep their usual behavior.

---

[Keyboard shortcuts and slash commands](shortcuts.md) · [Chat in the terminal](terminal.md) · [Inspect a run and edit its transcript](transcripts.md)
