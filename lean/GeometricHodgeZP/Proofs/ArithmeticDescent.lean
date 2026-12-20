-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.GeometricInterfaces
import GeometricHodgeZP.Proofs.RankComparison
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace GeometricHodgeZP

theorem e_optima_countable_of_finite_lifts_proof (S : SubvarSpace) (X : LocalClosedInput S)
    {ι : Type*} [Countable ι] (fam : ι → Finset S.Subvar)
    (hlift : ∀ Z, S.IsEOptimalIn X Z →
      ∃ i : ι, ∃ W ∈ fam i, W ∈ X.relClosed ∧ S.le Z W ∧ S.d W = S.d Z) :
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
    (A : ArithmeticInput S X) (σ : A.Galois) (Z : S.Subvar) :
    S.d (A.galAct σ Z) = S.d Z := by
  have hle1 : S.d Z ≤ S.d (A.galAct σ Z) := by
    obtain ⟨z, hzZ, hdz⟩ := A.d_attained Z
    have hmem : A.memPt (A.galPt σ z) (A.galAct σ Z) := (A.galPt_mem σ z Z).mp hzZ
    have h1 : A.dPt (A.galPt σ z) ≤ S.d (A.galAct σ Z) := A.d_ge_dPt (A.galAct σ Z) _ hmem
    rw [A.galPt_dPt, hdz] at h1
    exact h1
  have hle2 : S.d (A.galAct σ Z) ≤ S.d Z := by
    obtain ⟨w, hw, hdw⟩ := A.d_attained (A.galAct σ Z)
    have hmem : A.memPt (A.galPt σ⁻¹ w) Z := by
      have h1 := (A.galPt_mem σ⁻¹ w (A.galAct σ Z)).mp hw
      rwa [A.gal_inv σ Z] at h1
    have h1 : A.dPt (A.galPt σ⁻¹ w) ≤ S.d Z := A.d_ge_dPt Z _ hmem
    rw [A.galPt_dPt, hdw] at h1
    exact h1
  exact le_antisymm hle2 hle1

/-- Non-circular Section 2.3 deduction: from `GapLiftData` for an internal `e`-optimum
`Z_int`, derive `Y_int = Z_int` and hence `IsLow Z_int` via
`stacked_kernel_projection_rank_ge_proof`, `rank_comparison_forces_e_le_proof`, and
internal `e`-optimality. -/
theorem internal_optimum_is_low_of_gap_lift {S_int : SubvarSpace}
    {X_int : LocalClosedInput S_int} {IsLow : S_int.Subvar → Prop}
    {Z_int : S_int.Subvar} (hZ_opt : S_int.IsEOptimalIn X_int Z_int)
    (G : GapLiftData S_int X_int IsLow Z_int) : IsLow Z_int := by
  have hRankLow : S_int.d G.Y_int + S_int.dim Z_int ≤
      Module.finrank G.k (LinearMap.range G.dπ_q) := by
    have h := stacked_kernel_projection_rank_ge_proof
      G.Ω_q G.dπ_q G.diff G.baseProj G.ker_Ω_le
      (S_int.dim Z_int) G.sampleVecs G.sampleVecs_ker_Ω G.sampleVecs_base_indep
    rwa [G.diff_rank_eq_dY] at h
  have heLe : S_int.eDefect G.Y_int ≤ S_int.eDefect Z_int :=
    rank_comparison_forces_e_le_proof
      (S_int.d Z_int) (S_int.dim Z_int)
      (S_int.d G.Y_int) (S_int.dim G.Y_int)
      (Module.finrank G.k (LinearMap.range G.dπ_q))
      hRankLow G.dπ_rank_le
  have hEq : G.Y_int = Z_int := by
    by_contra hne
    have hlt := hZ_opt.2 G.Y_int G.Y_int_rc G.Z_le_Y (Ne.symm hne)
    linarith
  exact hEq ▸ G.Y_int_low

theorem arithmetic_optima_finite_and_descent_proof {S : SubvarSpace} {X : LocalClosedInput S}
    (A : ArithmeticInput S X) :
    (S.eOptimaIn X).Finite ∧ ∀ Z, S.IsEOptimalIn X Z → A.DefinedOverQbar Z := by
  have hCount : (S.eOptimaIn X).Countable :=
    e_optima_countable_of_finite_lifts_proof S X A.cdkFamily A.cdk_lift
  have hGal : ∀ σ Z, Z ∈ S.eOptimaIn X → A.galAct σ Z ∈ S.eOptimaIn X := by
    intro σ Z hZ
    refine ⟨A.gal_preserves_relClosed σ Z hZ.1, ?_⟩
    intro W hWX hle hne
    let W' := A.galAct σ⁻¹ W
    have hW'X : W' ∈ X.relClosed := A.gal_preserves_relClosed σ⁻¹ W hWX
    have hZW' : S.le Z W' := by
      have h1 := A.gal_preserves_le σ⁻¹ (A.galAct σ Z) W hle
      rwa [A.gal_inv σ Z] at h1
    have hZW'_ne : Z ≠ W' := by
      intro heq
      apply hne
      have h1 := congrArg (A.galAct σ) heq
      have hinv : A.galAct σ W' = W := by
        simpa [W'] using A.gal_inv σ⁻¹ W
      exact h1.trans hinv
    have hlt := hZ.2 W' hW'X hZW' hZW'_ne
    have hdZ := gal_preserves_d_of_pointwise A σ Z
    have hdW := gal_preserves_d_of_pointwise A σ⁻¹ W
    have heZ : S.eDefect (A.galAct σ Z) = S.eDefect Z := by
      simp [SubvarSpace.eDefect, hdZ, A.gal_preserves_dim]
    have heW : S.eDefect W' = S.eDefect W := by
      simp [SubvarSpace.eDefect, W', hdW, A.gal_preserves_dim]
    linarith
  have hDesc : ∀ Z, S.IsEOptimalIn X Z → A.DefinedOverQbar Z := by
    intro Z hZ
    exact A.definedOverQbar_of_countable_orbit Z
      (countable_orbit_forces_algebraic_proof A.galAct (S.eOptimaIn X) hCount hGal hZ)
  have hLevelDesc : ∀ Z', A.S_level.IsEOptimalIn A.X_level Z' → A.DefinedOverQbarLevel Z' :=
    A.level_descent_of_base hDesc
  have hLevelFin : (A.S_level.eOptimaIn A.X_level).Finite := by
    by_contra hInf
    obtain ⟨Z_int, hZ_opt, hNotBothLow⟩ := A.unbounded_optimizer_of_infinite hInf hLevelDesc
    obtain ⟨G⟩ := A.gap_lift_exists Z_int hZ_opt
    have hZLow : A.IsLow Z_int := internal_optimum_is_low_of_gap_lift hZ_opt G
    exact hNotBothLow ⟨A.low_implies_B_low Z_int hZLow, A.low_implies_H_low Z_int hZLow⟩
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
