# Audit Notes

All 25 declarations in `CLAIM_MAP.tsv` are checked by `scripts/audit.py` and `comparator/Challenge.lean`.

- **Zero custom axioms**: Every declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope of conditional vs unconditional rows**: The 12 numbered paper claims (Theorem 1.1(1)(a), 1.1(1)(b), 1.1(2), Propositions 2.1, 3.2, 4.3, Lemmas 3.1, 4.1, 4.2, 4.5, Theorem 4.4, Corollary 4.6) are proved from the explicit structured interfaces in `GeometricHodgeZP/Defs/GeometricInterfaces.lean`, which record external published/preprint results and unformalized complex-analytic/algebraic-geometry infrastructure as named hypotheses. The 13 remaining rows are unconditional Mathlib theorems (including `interfaces_nonvacuous`, which verifies model existence/consistency of the five abstract interfaces rather than applicability to arbitrary geometric variations).
- **External inputs**: Exact citations and roles (CDK 1995, Goel 2026 Hexagon 2612.01812v2, OpenAI December 11, 2026 preprint, BBT 2022, BKU 2024, Hamm–Lê 1985, and standard complex-analytic/algebraic geometry facts) are documented in `WHAT_TO_READ.md` and `CLAIM_MAP.tsv`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
