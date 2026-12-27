# The Strong Zilber-Pink Conjecture Proven for Geometric Variations of Hodge Structure

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v6` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/DKGRX.RVZLT  
**Preprint (Zenodo, v6):** https://doi.org/10.5281/zenodo.25670441  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25438044  
**Hexagon Math:** https://hexagonmath.org/2612.05291

## Abstract

We prove the strong Zilber–Pink conjecture of Baldi, Klingler, and Ullmo for every polarizable pure integral variation of Hodge structure arising as a rational subquotient of tensor constructions on the cohomology of smooth projective families over smooth complex quasi-projective bases. Whereas earlier work handled the factorwise positive-period-dimensional locus, we show that for each fixed admissible period quotient the full atypical Hodge locus is a finite union of maximal atypical special subvarieties, including both zero-period-dimensional loci and subvarieties mapped into the singular locus of the period image. When the variation has level at least three, we prove that the entire strict Hodge locus is algebraic, without assuming simplicity of the adjoint generic Mumford–Tate group. For a fixed embedded base and variation, we also bound the sum of the degrees of subvarieties optimal for the Hodge defect inside any irreducible locally closed complex subvariety purely in terms of its degree, with no field-of-definition or generic-finiteness hypothesis.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/tree/main/lean

## Contents

- `paper/strong_zilber_pink_geometric_variations_hodge_structure_v6.pdf`: the paper (v6, 17 pages).
- `paper/strong_zilber_pink_geometric_variations_hodge_structure_v6.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 04:14:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980876** (`2026-12-20 04:35:24 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v2/SHA256SUMS.txt) (31 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:52:33 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980922** (`2026-12-20 12:09:15 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v3/SHA256SUMS.txt) (38 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 06:25:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981036** (`2026-12-21 07:02:44 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 21:34:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981232** (`2026-12-22 21:54:25 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 16:41:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981456** (`2026-12-24 17:52:55 UTC`)
- **`v6`** — [`timestamps/v6/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v6/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v6/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/main/timestamps/v6/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 23:30:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981756** (`2026-12-26 23:49:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
