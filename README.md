# The Strong Zilber-Pink Conjecture Proven for Geometric Variations of Hodge Structure

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 20, 2026 UTC; mathematics unchanged since `v1`; Lean 4 formalization added)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25448980](https://doi.org/10.5281/zenodo.25448980) · [Zenodo (`v1`): 10.5281/zenodo.25438045](https://doi.org/10.5281/zenodo.25438045) · [Latest version (Zenodo): 10.5281/zenodo.25438044](https://doi.org/10.5281/zenodo.25438044)  
**GitHub release tags:** [`v2`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/v2) · [`v1`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/v1) · **Lean 4 formalization:** [lean/](lean/) ([guide](lean/WHAT_TO_READ.md)) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/main/timestamps)

[Read the v2 paper](paper/strong_zilber_pink_geometric_variations_hodge_structure_v2.pdf) · [v2 LaTeX source](paper/strong_zilber_pink_geometric_variations_hodge_structure_v2.tex)

## Summary

We prove the strong Zilber-Pink conjecture of Baldi, Klingler and Ullmo for the cohomology of smooth projective families over smooth complex quasi-projective bases. The atypical Hodge locus is a finite union of atypical special subvarieties, including the cases of zero period dimension and singular period image. For variations of level at least three the entire strict Hodge locus is algebraic. In a fixed geometric variation we bound the sum of the degrees of subvarieties optimal for the Hodge defect in terms of the degree of the input, independently of its field of definition. We use finite-precision comparison for geometric periods and absolute Hodge tensors. A uniform incidence argument on powers of the base and a comparison of two defects carry the bound to arbitrary complex families, with no generic finiteness hypothesis on the period map. To the extent permitted by Mathlib, these results are verified in Lean.

## Contents

- `paper/strong_zilber_pink_geometric_variations_hodge_structure_v2.pdf` — Version v2 preprint (12 pages, US Letter)
- `paper/strong_zilber_pink_geometric_variations_hodge_structure_v2.tex` — Standalone LaTeX source (`amsart`) for version v2
- `lean/` — Lean 4.35.0 formalization, claim map, audit scripts, and [verification guide](lean/WHAT_TO_READ.md)
- `comparator/` — Independent `lake comparator` challenge file and configuration
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)
- `LICENSE` — Apache License 2.0 (applies to `lean/` and `comparator/`)
- `NOTICE` — Rights notice

## Rights

- `paper/strong_zilber_pink_geometric_variations_hodge_structure_v2.pdf` and `paper/strong_zilber_pink_geometric_variations_hodge_structure_v2.tex`: All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 04:14:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980876** (`2026-12-20 04:35:24 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (31 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:52:33 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980922** (`2026-12-20 12:09:15 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
