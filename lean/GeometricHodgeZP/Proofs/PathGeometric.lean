-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.PathGeometric

@[expose] public section

namespace GeometricHodgeZP

/-- Iterated Hamm--Lê general affine hyperplane cutting (`Section 2.2`, lines 274--285):
starting from a smooth affine family `A` of relative dimension `m ≥ degK i` with an
injective three-realization geometric pullback from summand `i`, `m - degK i` successive
general affine hyperplane cuts produce a smooth affine family `A_final` of relative
dimension `degK i` with an injective three-realization geometric pullback from summand `i`. -/
private lemma hamm_le_iterated_cut_to_rel_dim (D : SmoothProjCohomologyData) (i : D.Summand) :
    ∀ (steps : ℕ) (A : D.AffineFamily),
      D.affineRelDim A = D.degK i + steps →
      D.InjPullbackFromSummand i A →
      ∃ A_final : D.AffineFamily,
        D.affineRelDim A_final = D.degK i ∧ D.InjPullbackFromSummand i A_final := by
  intro steps
  induction steps with
  | zero =>
    intro A hdim hinj
    exact ⟨A, by simpa using hdim, hinj⟩
  | succ m ih =>
    intro A hdim hinj
    have hlt : D.degK i < D.affineRelDim A := by omega
    obtain ⟨A', hdim', hcut⟩ := D.hamm_le_hyperplane_cut (D.degK i) A hlt
    have hdim'_eq : D.affineRelDim A' = D.degK i + m := by omega
    exact ih A' hdim'_eq (D.injPullback_comp hinj hcut)

/-- **Section 2.2 (arbitrary-degree path-geometricity of smooth projective cohomology)**:
proves `D.IsPathGeomLevel` for any finite direct sum of smooth projective cohomology
summands in arbitrary degrees `k_i`: degrees `k_i > 2 b_i` vanish, while for `k_i ≤ 2 b_i`
the embedding bound `b_i ≤ N_i` gives `k_i ≤ b_i + N_i`, so affine replacement followed by
`b_i + N_i - k_i` Hamm--Lê hyperplane cuts yields an injective three-realization pullback
into a generator of relative dimension `k_i`, whence OpenAI Proposition 10.1 and
Theorem 10.4 establish path-geometricity on the level cover. Wired directly into
Proposition 2.1. -/
theorem path_geometric_of_smooth_proj_cohomology_proof (D : SmoothProjCohomologyData) :
    D.IsPathGeomLevel := by
  apply D.pathGeomLevel_of_all_summands
  intro i
  by_cases hgt : 2 * D.relDim i < D.degK i
  · exact D.pathGeom_of_deg_gt_two_dim i hgt
  · have hle : D.degK i ≤ 2 * D.relDim i := Nat.le_of_not_lt hgt
    obtain ⟨A₀, hdim₀, hinj₀⟩ := D.affine_replacement i hle
    have hbn : D.relDim i ≤ D.embedDim i := D.relDim_le_embedDim i
    have hk_le : D.degK i ≤ D.affineRelDim A₀ := by omega
    obtain ⟨A_final, hdim_f, hinj_f⟩ :=
      hamm_le_iterated_cut_to_rel_dim D i (D.affineRelDim A₀ - D.degK i) A₀ (by omega) hinj₀
    exact D.pathGeom_of_inj_into_relDim_eq i A_final hdim_f hinj_f

end GeometricHodgeZP
