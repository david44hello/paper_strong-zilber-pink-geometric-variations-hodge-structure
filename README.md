# The Strong Zilber-Pink Conjecture Proven for Geometric Variations of Hodge Structure

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/DKGRX.RVZLT  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25544512  
**Zenodo Concept DOI:** https://doi.org/10.5281/zenodo.25438044  
**Hexagon Math:** https://hexagonmath.org/2612.05291

## Abstract

We prove the strong Zilber-Pink conjecture of Baldi, Klingler and Ullmo for the cohomology of smooth projective families, working componentwise on smooth complex quasi-projective bases. For each fixed admissible period quotient, the atypical Hodge locus is a finite union of atypical special subvarieties, including the cases of zero period dimension and singular period image. For geometric variations of BKU level at least three, the entire strict Hodge locus is algebraic. In a fixed geometric variation we bound the sum of the degrees of subvarieties optimal for the Hodge defect for every irreducible locally closed input in terms of its degree, independently of its field of definition. We use finite-precision comparison for geometric periods and absolute Hodge tensors. A uniform incidence argument on powers of the base and a comparison of two defects carry the bound to arbitrary complex families, with no generic finiteness hypothesis on the period map.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/v4/lean (checked with lake comparator using nanoda 0.4.32). Of 32 checked statements, 20 are supporting deductions proved under their stated abstract hypotheses (17 used directly inside the 12 paper deductions, plus three separate checks of the numerical criterion, the monodromy swap, and interface consistency), and 12 (Theorem 1.1 in three parts, Propositions 2.1, 3.2 and 4.3, Lemmas 3.1, 4.1, 4.2 and 4.5, Theorem 4.4 and Corollary 4.6) are conditional deductions proved from explicit mathematical interfaces in GeometricHodgeZP/Defs/ passed as theorem inputs rather than custom Lean axioms. These interfaces assume the specific consequences needed by the formal proofs from cited results, standard facts, and parts of this paper's own arguments across Sections 2-4 (not formalized in Lean). General geometric variations and their satisfaction of these interfaces are not formalized in Lean.

## Repository Contents

- `paper/strong_zilber_pink_geometric_variations_hodge_structure_v4.pdf` — Frozen `v4` manuscript PDF.
- `paper/strong_zilber_pink_geometric_variations_hodge_structure_v4.tex` — Public LaTeX source for `v4`.
- `lean/` — Lean 4 formalization (`GeometricHodgeZP`, 32 compared statements, `0` custom axioms).
- `SHA256SUMS` — SHA-256 checksums for repository files.

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization and repository documentation (`lean/`): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE).


<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 04:14:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980876** (`2026-12-20 04:35:24 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v2/SHA256SUMS.txt) (31 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:52:33 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980922** (`2026-12-20 12:09:15 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v3/SHA256SUMS.txt) (38 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 06:25:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981036** (`2026-12-21 07:02:44 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 21:34:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981232** (`2026-12-22 21:54:25 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
