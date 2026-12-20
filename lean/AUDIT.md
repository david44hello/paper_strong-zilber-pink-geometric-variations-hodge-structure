# Kernel axiom audit

Lean reported dependencies for 25 distinct declarations in 25 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `GeometricHodgeZP.arithmetic_optima_finite_and_descent` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.atypical_hodge_locus_finite_union` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.bku_numerical_atypical_iff_delta_lt` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.common_section_fiber_bound` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.countable_orbit_forces_algebraic` | 15 | None |
| `GeometricHodgeZP.delta_optimal_is_e_optimal` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.descending_ideal_chain_captures_simple_factor` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.e_optima_countable_of_finite_lifts` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.graded_simple_lie_generated_by_high_degrees` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.high_level_strict_hodge_locus_algebraic` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.hodge_grading_drop_forces_high_eq` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.incidence_telescoping_contradiction` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.interfaces_nonvacuous` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.main_atypical_finite_union` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.main_defect_inclusion_and_degree_bound` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.main_high_level_algebraic` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.maximal_special_in_closed_finite_and_optimal` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.open_restriction_e_optimal_and_sigma_le` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.p1_times_p1_swap_monodromy` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.rank_comparison_forces_e_le` | 17 | `Quot.sound`, `propext` |
| `GeometricHodgeZP.special_codimension_le_horizontal_drop` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.special_codimension_le_orbit_drop` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.stacked_kernel_projection_rank_ge` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.subquotient_e_optimal_subset` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricHodgeZP.uniform_e_optima_degree_bound` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
