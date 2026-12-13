# Coder

Our goal is to port Microsoft Freehand from `external/FreeHand-main/` to idiomatic Rust.
Start with authentication and a minimal agent loop. Use the upstream source and
tests to understand behavior, and document any intentional differences.

Treat **everything under `external/` as read-only**. Never edit, move, delete,
format, or generate files there. Run builds and tests from the Rust project
and keep all implementation, fixtures, caches, and build output outside
`external/`. Coder must build and run independently of the reference tree.

Use concise text diagrams when they help explain changes or results.
