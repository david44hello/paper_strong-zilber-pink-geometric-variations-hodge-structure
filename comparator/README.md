# Comparator Challenge

This folder holds the independent statement challenge (`Challenge.lean`) and configuration (`comparator.json`) for checking all 32 declarations in `../lean/` with `lake comparator`.

## Modes Checked

From a workspace exposing both `GeometricHodgeZP` and `Challenge` (using `comparator/lakefile.toml` and `comparator/comparator.json`, with `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`), all three runs check the 32 target declarations and their dependencies exported by `lake comparator`:

- **Standard mode:** `lake comparator --config=comparator.json` (Lean default kernel and bundled `nanoda`).
- **Paranoid mode:** `lake comparator --paranoid --config=comparator.json` (Lean default kernel, Lean paranoid kernel `leanchecker-paranoid`, `lean4lean`, bundled `nanoda`, `con-leche`, and `con-ron`).
- **Standalone `nanoda 0.4.32` mode:** configure `"external_kernels": { "nanoda": ["<path-to-nanoda-0.4.32>"] }` with `enable_nanoda` omitted or `false`, and run `lake comparator --config=<config>` (Lean default kernel and standalone `nanoda 0.4.32`).

All seven export checker runs passed across all 32 targets and their dependencies (bundled and standalone `nanoda` are two runs of one implementation, and Lean default and paranoid are two modes of Lean's kernel; no separate whole-library export was run beyond the 32 target exports and their dependencies).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
