-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.GeometricInterfaces
import GeometricHodgeZP.Proofs.PathGeometric
import GeometricHodgeZP.Proofs.RankComparison
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace GeometricHodgeZP

theorem e_optima_countable_of_finite_lifts_proof (S : SubvarSpace) (X : LocalClosedInput S)
    {ι : Type*} [Countable ι] (fam : ι → Finset S.Subvar)
    (hlift : ∀ Z, S.IsEOptimalIn X Z →
      ∃ i : ι, ∃ W ∈ fam i, W ∈ X.relClosed ∧ S.le Z W ∧ S.d W ≤ S.d Z) :
    (S.eOptimaIn X).Countable := by
  have hsub : S.eOptimaIn X ⊆ ⋃ i : ι, (fam i : Set S.Subvar) := by
    intro Z hZ
    obtain ⟨i, W, hWmem, hWX, hZW, hdW⟩ := hlift Z hZ
    have hZW_eq : Z = W := by
      by_contra hne
      have hrc : S.relClosedIn Z W := X.relClosed_of_le hZ.1 hWX hZW
      have hdim : S.dim Z < S.dim W := S.dim_lt_of_relClosed_ne hrc hne
      have hlt : S.eDefect Z < S.eDefect W := hZ.2 W hWX hZW hne
      dsimp only [SubvarSpace.eDefect] at hlt
      omega
    subst hZW_eq
    exact Set.mem_iUnion.mpr ⟨i, hWmem⟩
  exact (Set.countable_iUnion fun i => (fam i).countable_toSet).mono hsub

theorem countable_orbit_forces_algebraic_proof {G α : Type*} [Group G] (act : G → α → α)
    (P : Set α) (hP : P.Countable) (hact : ∀ g x, x ∈ P → act g x ∈ P)
    {x : α} (hx : x ∈ P) :
    (Set.range (fun g : G => act g x)).Countable := by
  have hsub : Set.range (fun g : G => act g x) ⊆ P := by
    rintro _ ⟨g, rfl⟩
    exact hact g x hx
  exact hP.mono hsub

/-- Derive `d(σ Z) = d(Z)` from pointwise `Aut(ℂ/Q̄)`-invariance of `d({z})` (Goel
Theorem 1.2) and the pointwise maximum formula `d(Z) = max_{z ∈ Z(ℂ)} d({z})`. -/
theorem gal_preserves_d_of_pointwise {S : SubvarSpace} {X : LocalClosedInput S}
    (D : DescentInput S X) (σ : D.Galois) (Z : S.Subvar) :
    S.d (D.galAct σ Z) = S.d Z := by
  have hle1 : S.d Z ≤ S.d (D.galAct σ Z) := by
    obtain ⟨z, hzZ, hdz⟩ := D.d_attained Z
    have hmem : D.memPt (D.galPt σ z) (D.galAct σ Z) := (D.galPt_mem σ z Z).mp hzZ
    have h1 : D.dPt (D.galPt σ z) ≤ S.d (D.galAct σ Z) := D.d_ge_dPt (D.galAct σ Z) _ hmem
    rw [D.galPt_dPt, hdz] at h1
    exact h1
  have hle2 : S.d (D.galAct σ Z) ≤ S.d Z := by
    obtain ⟨w, hw, hdw⟩ := D.d_attained (D.galAct σ Z)
    have hmem : D.memPt (D.galPt σ⁻¹ w) Z := by
      have h1 := (D.galPt_mem σ⁻¹ w (D.galAct σ Z)).mp hw
      rwa [D.gal_inv σ Z] at h1
    have h1 : D.dPt (D.galPt σ⁻¹ w) ≤ S.d Z := D.d_ge_dPt Z _ hmem
    rw [D.galPt_dPt, hdw] at h1
    exact h1
  exact le_antisymm hle2 hle1

/-- Section 2.1 `Q̄`-descent theorem applied uniformly to any `DescentInput S X` (used on
both the base `S` and its finite étale level-4 cover `S_level`). Proves `d(W) = d(Z)`
from `cdk_lift`'s `d(W) ≤ d(Z)` and `S.d_mono`. -/
theorem descent_of_descent_input {S : SubvarSpace} {X : LocalClosedInput S}
    (D : DescentInput S X) :
    ∀ Z, S.IsEOptimalIn X Z → D.DefinedOverQbar Z := by
  have hCount : (S.eOptimaIn X).Countable := by
    refine e_optima_countable_of_finite_lifts_proof S X D.cdkFamily ?_
    intro Z hZ
    obtain ⟨idx, W, hWmem, hWX, hZW, hdW_le⟩ := D.cdk_lift Z hZ.1
    exact ⟨idx, W, hWmem, hWX, hZW, hdW_le⟩
  have hGal : ∀ σ Z, Z ∈ S.eOptimaIn X → D.galAct σ Z ∈ S.eOptimaIn X := by
    intro σ Z hZ
    refine ⟨D.gal_preserves_relClosed σ Z hZ.1, ?_⟩
    intro W hWX hle hne
    let W' := D.galAct σ⁻¹ W
    have hW'X : W' ∈ X.relClosed := D.gal_preserves_relClosed σ⁻¹ W hWX
    have hZW' : S.le Z W' := by
      have h1 := D.gal_preserves_le σ⁻¹ (D.galAct σ Z) W hle
      rwa [D.gal_inv σ Z] at h1
    have hZW'_ne : Z ≠ W' := by
      intro heq
      apply hne
      have h1 := congrArg (D.galAct σ) heq
      have hinv : D.galAct σ W' = W := by
        simpa [W'] using D.gal_inv σ⁻¹ W
      exact h1.trans hinv
    have hlt := hZ.2 W' hW'X hZW' hZW'_ne
    have hdZ := gal_preserves_d_of_pointwise D σ Z
    have hdW := gal_preserves_d_of_pointwise D σ⁻¹ W
    have heZ : S.eDefect (D.galAct σ Z) = S.eDefect Z := by
      simp [SubvarSpace.eDefect, hdZ, D.gal_preserves_dim]
    have heW : S.eDefect W' = S.eDefect W := by
      simp [SubvarSpace.eDefect, W', hdW, D.gal_preserves_dim]
    linarith
  intro Z hZ
  exact D.definedOverQbar_of_countable_orbit Z
    (countable_orbit_forces_algebraic_proof D.galAct (S.eOptimaIn X) hCount hGal hZ)

/-- Non-circular Section 2.3 deduction: from `OpenAIGapData` for an internal `e`-optimum
`Z_int`, lift `s = dim Z_int` sample vectors from residue field `κ` to `ker J_K ∩ ker Ω_K`
via `residue_lift_sample_vecs_of_gap_proof` (using `residue_rank_eq_of_gap` +
`stacked_rank_increase`), then apply `stacked_kernel_projection_rank_ge_proof` on the full
tangent space `T_q T = ker J_K` and `rank_comparison_forces_e_le_proof` to deduce
`Y_int = Z_int` and hence `IsLow Z_int` (valid for both `s = 0` and `s > 0`). -/
theorem internal_optimum_is_low_of_openai_gap {S_int : SubvarSpace}
    {X_int : LocalClosedInput S_int} {IsLow : S_int.Subvar → Prop}
    {Z_int : S_int.Subvar} (hZ_opt : S_int.IsEOptimalIn X_int Z_int)
    (G : OpenAIGapData S_int X_int IsLow Z_int) : IsLow Z_int := by
  obtain ⟨v, hvΩ, hvInd⟩ :=
    residue_lift_sample_vecs_of_gap_proof G.ι G.ι_inj G.π G.J G.Ω_mat G.P0_mat
      G.gap_JΩ G.gap_JΩP0 (S_int.dim Z_int) G.vbar G.vbar_ker_J G.vbar_ker_Ω G.vbar_P0_indep
  let Ω_res : LinearMap.ker (G.J.map G.ι).mulVecLin →ₗ[G.K] (G.mΩ → G.K) :=
    (G.Ω_mat.map G.ι).mulVecLin.comp (LinearMap.ker (G.J.map G.ι).mulVecLin).subtype
  have hker : LinearMap.ker Ω_res ≤ LinearMap.ker (G.diff.comp G.dπ_q) := by
    intro t ht
    rw [LinearMap.mem_ker]
    exact G.ker_Ω_le t ht
  have hv_base_ind : LinearIndependent G.K (fun i => G.baseProj (G.dπ_q (v i))) := by
    have hfun : (fun i => G.baseProj (G.dπ_q (v i))) =
        (fun i => (G.P0_mat.map G.ι).mulVec (v i).1) := by
      ext i j
      exact congrFun (G.baseProj_comp_dπ (v i)) j
    rw [hfun]
    exact hvInd
  have hRankLow : S_int.d G.Y_int + S_int.dim Z_int ≤
      Module.finrank G.K (LinearMap.range G.dπ_q) := by
    have h := stacked_kernel_projection_rank_ge_proof
      Ω_res G.dπ_q G.diff G.baseProj hker
      (S_int.dim Z_int) v hvΩ hv_base_ind
    rwa [G.diff_rank_eq_dY] at h
  have heLe : S_int.eDefect G.Y_int ≤ S_int.eDefect Z_int :=
    rank_comparison_forces_e_le_proof
      (S_int.d Z_int) (S_int.dim Z_int)
      (S_int.d G.Y_int) (S_int.dim G.Y_int)
      (Module.finrank G.K (LinearMap.range G.dπ_q))
      hRankLow G.dπ_rank_le
  have hEq : G.Y_int = Z_int := by
    by_contra hne
    have hlt := hZ_opt.2 G.Y_int G.Y_int_rc G.Z_le_Y (Ne.symm hne)
    linarith
  exact hEq ▸ G.Y_int_low

theorem arithmetic_optima_finite_and_descent_proof {S : SubvarSpace} {X : LocalClosedInput S}
    (A : ArithmeticInput S X) :
    (S.eOptimaIn X).Finite ∧ ∀ Z, S.IsEOptimalIn X Z → A.baseDescent.DefinedOverQbar Z := by
  have hDesc : ∀ Z, S.IsEOptimalIn X Z → A.baseDescent.DefinedOverQbar Z :=
    descent_of_descent_input A.baseDescent
  have hLevelDesc : ∀ Z', A.S_level.IsEOptimalIn A.X_level Z' → A.levelDescent.DefinedOverQbar Z' :=
    descent_of_descent_input A.levelDescent
  have hLevelFin : (A.S_level.eOptimaIn A.X_level).Finite := by
    by_contra hInf
    obtain ⟨Z_int, hZ_opt, hZ_elig, hNotBothLow⟩ :=
      A.unbounded_optimizer_of_infinite hInf hLevelDesc
    have hPG : A.cohomData.IsPathGeomLevel :=
      path_geometric_of_smooth_proj_cohomology_proof A.cohomData
    obtain ⟨G⟩ := A.openai_sampling_and_gap_lift hPG Z_int hZ_opt.1 hZ_elig
    have hZLow : A.IsLow Z_int := internal_optimum_is_low_of_openai_gap hZ_opt G
    exact hNotBothLow
      ⟨A.low_implies_B_low Z_int hZ_elig hZLow,
        A.low_implies_H_low hPG Z_int hZ_elig hZLow⟩
  have hSub : S.eOptimaIn X ⊆ A.push '' (A.S_level.eOptimaIn A.X_level) := by
    intro Z hZ
    obtain ⟨Z', hZ'rc, hZ'push, hZ'dim, hZ'd⟩ := A.lift_exists Z hZ.1
    refine ⟨Z', ?_, hZ'push⟩
    refine ⟨hZ'rc, ?_⟩
    intro W' hW'rc hle' hne'
    have hWX : A.push W' ∈ X.relClosed := A.push_relClosed hW'rc
    have hZW : S.le Z (A.push W') := by
      rw [← hZ'push]
      exact A.push_mono hZ'rc hW'rc hle'
    have hZW_ne : Z ≠ A.push W' := by
      intro heq
      have hrc' : A.S_level.relClosedIn Z' W' := A.X_level.relClosed_of_le hZ'rc hW'rc hle'
      have hdim_lt : A.S_level.dim Z' < A.S_level.dim W' :=
        A.S_level.dim_lt_of_relClosed_ne hrc' hne'
      have hdim_eq : A.S_level.dim Z' = A.S_level.dim W' := by
        rw [hZ'dim, A.push_dim hW'rc, ← heq]
      omega
    have hlt := hZ.2 (A.push W') hWX hZW hZW_ne
    have heZ' : A.S_level.eDefect Z' = S.eDefect Z := by
      simp [SubvarSpace.eDefect, hZ'd, hZ'dim]
    have heW' : A.S_level.eDefect W' = S.eDefect (A.push W') := by
      simp [SubvarSpace.eDefect, A.push_d hW'rc, A.push_dim hW'rc]
    linarith
  exact ⟨(hLevelFin.image A.push).subset hSub, hDesc⟩

end GeometricHodgeZP
