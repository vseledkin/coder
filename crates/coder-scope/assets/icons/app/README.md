# C v2 application icons

`c-1024.png` is the original `alphabet/C-v2/icon.png` with no resampling.
SHA-256: `8432b9eaf0ce6a5b645fab91e3262afb09b0c6e8073c653ffbbed1361e17950d`.

`c_soft_trans.png` is the matching 1774 x 887 presentation on a pale canvas,
not the input for resizing. SHA-256: `d2a031d2b981c25c76a09cd87fd7b46554e654a7adf8119d68a9c57987a9e611`.

All application sizes are RGBA PNGs with transparent corners. The reductions
use Lanczos filtering of premultiplied color from the 1024 px master and the
same tile alpha at each size as Semanteka. The ribbon and tile colors are C's.

- `c-{size}.png`: 16, 24, 32, 48, 64, 128, 256, 512 and 1024 px.
- `c.ico`: the seven PNGs from 16 through 256 px for Windows and browsers.
- `c.icns`: 16, 32, 64, 128, 256, 512 and 1024 px with the macOS Dock
  inset applied inside each image (824 px inner canvas at 1024 px).

Use the ICNS directly for macOS. Do not add extra padding to it.
