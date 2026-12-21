# The Strong Zilber-Pink Conjecture Proven for Geometric Variations of Hodge Structure

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v3` (December 21, 2026 — Zenodo draft reserved 2026-12-21, 06:08 UTC; expanded Lean 4 formalization, mathematics unchanged since `v1`; first version December 20, 2026)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25473763](https://doi.org/10.5281/zenodo.25473763) · [Latest version (Zenodo): 10.5281/zenodo.25438044](https://doi.org/10.5281/zenodo.25438044)  
**GitHub release tag:** [`v3`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/v3) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/main/timestamps)

[Read the `v3` paper](paper/strong_zilber_pink_geometric_variations_hodge_structure_v3.pdf) · [`v3` LaTeX source](paper/strong_zilber_pink_geometric_variations_hodge_structure_v3.tex)

## Abstract

We prove the strong Zilber-Pink conjecture of Baldi, Klingler and Ullmo for the cohomology of smooth projective families over smooth complex quasi-projective bases. The atypical Hodge locus is a finite union of atypical special subvarieties, including the cases of zero period dimension and singular period image. For variations of level at least three the entire strict Hodge locus is algebraic. In a fixed geometric variation we bound the sum of the degrees of subvarieties optimal for the Hodge defect in terms of the degree of the input, independently of its field of definition. We use finite-precision comparison for geometric periods and absolute Hodge tensors. A uniform incidence argument on powers of the base and a comparison of two defects carry the bound to arbitrary complex families, with no generic finiteness hypothesis on the period map. These results are verified in Lean.

## Lean 4 Verification Scope

These results are verified in Lean 4 given the stated hypotheses, checked with `lake comparator` using `nanoda 0.4.32` ([`lean/`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/v3/lean), `32` compared statements):
- **20 of 32** checked statements are proved unconditionally (17 supporting results in their stated abstract settings and three separate checks of the numerical criterion, the monodromy swap and model consistency).
- **12 of 32** checked statements (Theorem 1.1 in three parts, Propositions 2.1, 3.2 and 4.3, Lemmas 3.1, 4.1, 4.2 and 4.5, Theorem 4.4 and Corollary 4.6) are proved from explicit geometric, Hodge-theoretic and analytic hypotheses passed as theorem inputs rather than custom Lean axioms. These inputs include transport of Hodge tensors, finite-precision comparison, sampling and rank estimates, strictness of projections, fiber and germ properties, and monodromy orbit containment.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem cross-references.

## Contents

- `paper/strong_zilber_pink_geometric_variations_hodge_structure_v3.pdf` — Preprint PDF (`v3`, 12 pages; MD5 `9b66627cb5f730f6b1aacf302adae479`)
- `paper/strong_zilber_pink_geometric_variations_hodge_structure_v3.tex` — Complete standalone LaTeX source (`v3`; MD5 `6761fd9e3b10868cea7a91b698fff575`)
- `lean/` — Lean 4 formalization (`32` compared statements: `20` unconditional + `12` from explicit theorem inputs)
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and guide (`nanoda 0.4.32`)
- `SHA256SUMS` — SHA-256 checksums for the `v3` release files (excluding `timestamps/`)

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 04:14:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980876** (`2026-12-20 04:35:24 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (31 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:52:33 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980922** (`2026-12-20 12:09:15 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (38 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 06:25:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981036** (`2026-12-21 07:02:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
