<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization.** The twelve deductions assume cited results and steps of this paper’s own proof in Sections 2–4, including descent and rank estimates. For Theorem 1.1(1)(b), [the containment hypothesis](GeometricHodgeZP/Defs/GeometricInterfaces.lean#L674-L676) fails in general because it fixes a single grading for all special subvarieties `Z`, whereas the paper chooses one for each `Z`.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The kernel accepted the proofs under their stated hypotheses. | passed |
| nanoda | An independent proof checker agreed with Lean. | passed |
| Comparator | The proofs match the 32 selected Lean statements. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_strong-zilber-pink-geometric-variations-hodge-structure/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization

Theorem numbers as in version 3 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure).

This folder gives conditional deductions for Theorems 1.1 and 4.4, Propositions 2.1, 3.2, and 4.3, Lemmas 3.1, 4.1, 4.2, and 4.5, and Corollary 4.6 of the paper. The comparison includes 12 paper deductions with explicit hypotheses and 20 supporting results. Three of the latter are separate checks of the numerical criterion, the swap example, and model consistency; the other 17 supporting results are used in the 12 paper deductions. The formalization uses Lean's three standard axioms with no custom axioms; genuine external published/preprint results (Cattani–Deligne–Kaplan 1995, Deligne 1971, Griffiths 1968, Goel 2026, OpenAI December 11, 2026 preprints, Bakker–Brunebarbe–Tsimerman 2022, Baldi–Klingler–Ullmo 2024, Hamm–Lê 1985, and standard algebraic/complex-analytic geometry theorems such as Northcott, Chevalley, Fiber Dimension Theorem, Krull/Remmert–Stein, Bertini hyperplane sections, and 1D curve normalization) enter explicitly as structure hypotheses.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the proof guide, scope of each claim, external inputs, and verification record.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain`) and run from the `lean/` directory:

```bash
bash scripts/check.sh
```

The command exits 0 and ends with:

```text
Audited 32 distinct declarations across 32 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
