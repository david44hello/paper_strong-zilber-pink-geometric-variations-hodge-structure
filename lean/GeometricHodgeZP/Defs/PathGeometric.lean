-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace GeometricHodgeZP

/-- Concrete Section 2.2 smooth-projective cohomology summand data and Hamm--Lê / OpenAI
Proposition 10.1 inputs for proving path-geometricity (`OpenAI Definition 6.7`) in arbitrary
cohomological degree `k` (Section 2.2, lines 265--311).

External mathematical inputs recorded explicitly as fields:
- Vanishing of cohomology in degrees `k > 2b` for smooth projective fibers of dimension `b`;
- Affine replacement (complement of incidence in `X × (ℙ^N)^∨`): smooth affine family of
  relative dimension `b + N` with injective geometric pullback on `H^k` in all three
  realizations (Betti, de Rham, lisse dyadic);
- Hamm--Lê (1985, Theorem 1.1.3(ii)): cutting a smooth affine family of relative dimension
  `m > k` by a general affine hyperplane yields a smooth affine family of relative dimension
  `m - 1` with injective pullback on `H^k` (persisting across all three realizations by
  functoriality of comparison isomorphisms);
- OpenAI (December 11, 2026 preprint, Proposition 10.1, Definition 6.7, Theorem 10.4):
  an injective three-realization geometric pullback into `H^k` of a smooth affine family of
  relative dimension `k` (with smooth projective SNC compactification) makes the summand
  (with any Tate twist) path-geometric; finite direct sums and pullbacks to the finite étale
  level-4 cover preserve path-geometricity.

From these inputs, `path_geometric_of_smooth_proj_cohomology` PROVES `IsPathGeomLevel` in
Lean for arbitrary degrees `k` (proving `k ≤ 2b ≤ b + N` and iterating Hamm--Lê `b + N - k`
times down to relative dimension `k`). -/
structure SmoothProjCohomologyData where
  /-- Index set of the finitely many smooth projective cohomology summands in `V`. -/
  Summand : Type
  [summandFin : Fintype Summand]
  /-- Cohomological degree `k_i` of summand `i`. -/
  degK : Summand → ℕ
  /-- Relative dimension `b_i` of the smooth projective family for summand `i`. -/
  relDim : Summand → ℕ
  /-- Ambient projective space dimension `N_i` for the embedding `X_i ↪ ℙ^{N_i}_S` (`b_i ≤ N_i`). -/
  embedDim : Summand → ℕ
  relDim_le_embedDim : ∀ i : Summand, relDim i ≤ embedDim i
  /-- Smooth affine families over a dense open of `S` used as generators. -/
  AffineFamily : Type
  affineRelDim : AffineFamily → ℕ
  /-- Injective geometric pullback in all three realizations (Betti, de Rham, lisse dyadic)
  from summand `i` (untwisted, in degree `degK i`) into `H^{degK i}(A)`. -/
  InjPullbackFromSummand : Summand → AffineFamily → Prop
  /-- Injective geometric pullback in all three realizations on `H^k` between affine families. -/
  InjPullbackAffine : ℕ → AffineFamily → AffineFamily → Prop
  /-- Composition of injective three-realization geometric pullbacks. -/
  injPullback_comp : ∀ {i : Summand} {A B : AffineFamily},
    InjPullbackFromSummand i A → InjPullbackAffine (degK i) A B →
    InjPullbackFromSummand i B
  /-- Affine replacement (complement of incidence in `X_i × (ℙ^{N_i})^∨`): smooth affine
  family of relative dimension `b_i + N_i` with injective pullback from `H^{k_i}(X_i)`. -/
  affine_replacement : ∀ i : Summand, degK i ≤ 2 * relDim i →
    ∃ A₀ : AffineFamily, affineRelDim A₀ = relDim i + embedDim i ∧
      InjPullbackFromSummand i A₀
  /-- Hamm--Lê (1985, Theorem 1.1.3(ii)): general affine hyperplane section drops relative
  dimension from `m > k` to `m - 1` while keeping restriction on `H^k` injective (persisting
  in all three realizations by comparison functoriality). -/
  hamm_le_hyperplane_cut : ∀ (k : ℕ) (A : AffineFamily),
    k < affineRelDim A →
    ∃ A' : AffineFamily, affineRelDim A' = affineRelDim A - 1 ∧
      InjPullbackAffine k A A'
  /-- Predicate that summand `i` (with its Tate twist) is path-geometric (OpenAI Def 6.7). -/
  IsPathGeomSummand : Summand → Prop
  /-- Vanishing of cohomology above degree `2 b_i`: summands with `k_i > 2 b_i` are zero,
  hence path-geometric. -/
  pathGeom_of_deg_gt_two_dim : ∀ i : Summand, 2 * relDim i < degK i → IsPathGeomSummand i
  /-- OpenAI Proposition 10.1 + Definition 6.7 + strictness + Tate twist restoration:
  an injective three-realization geometric pullback into `H^{k_i}(A)` where `A` has
  relative dimension `k_i` (with good SNC compactification) makes summand `i` path-geometric. -/
  pathGeom_of_inj_into_relDim_eq : ∀ (i : Summand) (A : AffineFamily),
    affineRelDim A = degK i → InjPullbackFromSummand i A → IsPathGeomSummand i
  /-- Predicate that the direct-sum variation pulled back to the finite étale level-4 cover
  `S_level` is path-geometric (OpenAI Definition 6.7 & Theorem 10.4). -/
  IsPathGeomLevel : Prop
  /-- Direct sums of path-geometric summands and pullbacks to smooth finite étale covers
  are path-geometric (OpenAI Definition 6.7 & Theorem 10.4). -/
  pathGeomLevel_of_all_summands : (∀ i : Summand, IsPathGeomSummand i) → IsPathGeomLevel

attribute [instance] SmoothProjCohomologyData.summandFin

end GeometricHodgeZP
