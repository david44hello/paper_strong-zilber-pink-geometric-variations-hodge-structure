-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.GeometricInterfaces
import GeometricHodgeZP.Proofs.Uniformity
import GeometricHodgeZP.Proofs.PeriodAndAtypical
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace GeometricHodgeZP

open scoped BigOperators

theorem hodge_grading_drop_forces_high_eq_proof (s : Finset ℤ) (Δ : ℤ → ℕ)
    (hneg1 : (-1 : ℤ) ∈ s) (hsum : s.sum Δ ≤ Δ (-1)) :
    ∀ i ∈ s, i ≠ -1 → Δ i = 0 := by
  intro i hi hne
  have hsplit : s.sum Δ = Δ (-1) + (s.erase (-1)).sum Δ :=
    (Finset.add_sum_erase s Δ hneg1).symm
  have hrest_zero : (s.erase (-1)).sum Δ = 0 := by omega
  have hi_erase : i ∈ s.erase (-1) := Finset.mem_erase.mpr ⟨hne, hi⟩
  exact Finset.sum_eq_zero_iff.mp hrest_zero i hi_erase

/-- Non-circular derivation of Lemma 4.5 from `horiz_cut_out` (`h(S) - h(Z)` local horizontal
defining equations), `escaping_arc_of_not_le` (Griffiths transversality + hyperplane cutting),
`horizontal_ode_uniqueness` (ODE uniqueness for horizontal arcs), `special_preimage_germ_le`
(CDK + specialness), and the general `analytic_dim_thm`. -/
theorem special_codimension_le_horizontal_drop_proof {S : SubvarSpace}
    (P : PeriodQuotientSystem S) (Z : S.Subvar) (hZ : S.IsSpecial Z) :
    S.dim S.ambient - S.dim Z ≤ P.h S.ambient - P.h Z := by
  have hHorizInPre : P.germLe (P.horizZeroGerm Z) (P.preimageDomainGerm Z) := by
    by_contra hnot
    obtain ⟨arc, hesc⟩ := P.escaping_arc_of_not_le hZ hnot
    exact P.horizontal_ode_uniqueness hZ arc hesc
  have hHorizInZ : P.germLe (P.horizZeroGerm Z) (P.germOf Z Z) :=
    P.germLe_trans hHorizInPre (P.special_preimage_germ_le hZ)
  have hdim_horiz : P.germDim (P.horizZeroGerm Z) ≤ S.dim Z := by
    have h1 := P.germDim_mono hHorizInZ
    rwa [P.germDim_of Z Z (S.le_refl Z)] at h1
  have hdim_thm : P.germDim (P.germOf Z S.ambient) ≤
      P.germDim (P.horizZeroGerm Z) + (P.h S.ambient - P.h Z) :=
    P.analytic_dim_thm (P.horiz_cut_out hZ)
  rw [P.germDim_of Z S.ambient (S.le_ambient Z)] at hdim_thm
  omega

/-- Corollary 4.6: wired explicitly through Lemma 4.5, Hodge grading drop, per-rational-factor
level `≥ 3`, real-factor containment, rational-factor descent, monodromy orbit containment,
and Proposition 3.2. -/
theorem high_level_strict_hodge_locus_algebraic_proof {S : SubvarSpace}
    (P : PeriodQuotientSystem S) (hlev : P.levelGeThree) :
    S.IsFiniteUnionOf { Z | S.IsProperSpecial Z } := by
  classical
  -- Step 1: Every proper special `Z` satisfies `e(Z) < e(S)`.
  have hDrop : ∀ Z, S.IsProperSpecial Z → S.eDefect Z < S.eDefect S.ambient := by
    intro Z hZ
    by_contra hge
    push Not at hge
    have hHoriz : S.dim S.ambient - S.dim Z ≤ P.h S.ambient - P.h Z :=
      special_codimension_le_horizontal_drop_proof P Z hZ.1
    have hdim_le : S.dim Z ≤ S.dim S.ambient := S.dim_mono (S.le_ambient Z)
    have hd_le : S.d Z ≤ S.d S.ambient := S.d_mono (S.le_ambient Z)
    have hh_le : P.h Z ≤ P.h S.ambient := P.h_mono (S.le_ambient Z)
    have hd_le_h : S.d S.ambient - S.d Z ≤ P.h S.ambient - P.h Z := by
      dsimp only [SubvarSpace.eDefect] at hge
      omega
    have hsum_le : P.negDegrees.sum (fun i => P.gradeDrop Z i) ≤ P.gradeDrop Z (-1) := by
      rw [P.gradeDrop_sum Z hZ.1, P.gradeDrop_negOne Z hZ.1]
      exact hd_le_h
    have hhigh_zero : ∀ i ∈ P.negDegrees, i ≠ -1 → P.gradeDrop Z i = 0 :=
      hodge_grading_drop_forces_high_eq_proof P.negDegrees (P.gradeDrop Z) P.negOne_mem hsum_le
    have hall_rat : ∀ q : P.RatSimpleFactor, P.ratFactorContained Z q := by
      intro q
      obtain ⟨r, hr_lev⟩ := hlev q
      have hreal : P.realFactorContained Z q r :=
        P.real_factor_contained_of_high_eq Z q r hZ.1 hr_lev hhigh_zero
      exact P.rat_factor_contained_of_real Z q r hZ.1 hreal
    exact hZ.2 (P.monodromy_orbit_forces_ambient Z hZ.1 hall_rat)
  -- Step 2: Every proper special `Z` enlarges to a proper special `e`-optimum in `S`.
  obtain ⟨C, hC⟩ := uniform_e_optima_degree_bound_proof P.uniformBound
  have hEFin : (S.eOptima S.ambient).Finite :=
    finite_of_sigmaEIn_le_nat S S.ambientInput (hC S.ambient)
  let F_sp : Finset S.Subvar := hEFin.toFinset.filter (fun W => S.IsProperSpecial W)
  refine ⟨F_sp, ?_, ?_⟩
  · intro W hW
    exact (Finset.mem_filter.mp hW).2
  · intro Z hZ
    have hlb : ∀ W, W ∈ S.ambientInput.relClosed → -(S.dim S.ambient : ℤ) ≤ S.eDefect W := by
      intro W _
      have hdim : S.dim W ≤ S.dim S.ambient := S.dim_mono (S.le_ambient W)
      dsimp only [SubvarSpace.eDefect]
      omega
    obtain ⟨W, hWcl, hZW, hWle, hWopt⟩ :=
      exists_optimal_enlargement_in S S.ambientInput Z hZ.1.1 S.eDefect hlb
    have hWe : S.IsEOptimal S.ambient W := ⟨hWcl, hWopt⟩
    have hWlt : S.eDefect W < S.eDefect S.ambient := lt_of_le_of_lt hWle (hDrop Z hZ)
    have hWne : W ≠ S.ambient := fun heq => by rw [heq] at hWlt; exact lt_irrefl _ hWlt
    have hWsp : S.IsSpecial W := by
      refine ⟨hWcl, ?_⟩
      intro W' hW'cl hWW' hmt
      by_contra hne
      have hlt := hWopt W' hW'cl hWW' (Ne.symm hne)
      have hd : S.d W' = S.d W := S.mtGroup_eq_imp_d_eq hmt
      have hrc : S.relClosedIn W W' := S.relClosedIn_of_le hWcl hWW' (S.le_ambient W')
      have hdim_lt : S.dim W < S.dim W' := S.dim_lt_of_relClosed_ne hrc (Ne.symm hne)
      dsimp only [SubvarSpace.eDefect] at hlt
      omega
    exact ⟨W, Finset.mem_filter.mpr ⟨hEFin.mem_toFinset.mpr hWe, ⟨hWsp, hWne⟩⟩, hZW⟩

/-! ### Section 4.6: Full-Preimage Finite-Étale Cover Descent & Theorem 1.1 Assembly -/

/-- Helper: membership in `(G.preimageInput S.ambientInput).relClosed` equals `coverBase.isClosed`. -/
theorem mem_preimage_ambient_iff {S : SubvarSpace} (G : GeometricVHSSystem S)
    {Z' : G.coverBase.Subvar} :
    Z' ∈ (G.preimageInput S.ambientInput).relClosed ↔ G.coverBase.isClosed Z' := by
  rw [G.preimageInput_ambient]
  rfl

/-- Helper: `coverBase.ambient` is relatively closed in the full ambient preimage. -/
theorem cover_ambient_mem_preimage {S : SubvarSpace} (G : GeometricVHSSystem S) :
    G.coverBase.ambient ∈ (G.preimageInput S.ambientInput).relClosed :=
  (mem_preimage_ambient_iff G).mpr (G.coverBase.relClosedIn_refl G.coverBase.ambient)

/-- Under the connected finite étale cover `ν : S' → S`, `IsSpecial` descends from `S'` to `S`. -/
theorem nu_isSpecial_of_cover {S : SubvarSpace} (G : GeometricVHSSystem S)
    {Z' : G.coverBase.Subvar} (hZ' : G.coverBase.IsSpecial Z') :
    S.IsSpecial (G.nu Z') := by
  have hZ'pre : Z' ∈ (G.preimageInput S.ambientInput).relClosed :=
    (mem_preimage_ambient_iff G).mpr hZ'.1
  have hcl : S.isClosed (G.nu Z') := G.nu_relClosed hZ'pre
  refine ⟨hcl, ?_⟩
  intro W hWcl hle hmt
  obtain ⟨W', hW'pre, hW'nu, hZ'W'⟩ :=
    G.lift_enlargement (X := S.ambientInput) hcl hWcl hle hZ'pre rfl
  have hW'cl : G.coverBase.isClosed W' := (mem_preimage_ambient_iff G).mp hW'pre
  have hmt' : G.coverBase.mtGroup W' = G.coverBase.mtGroup Z' :=
    ((G.nu_mtGroup_iff hZ'pre hW'pre hZ'W').mpr (by simpa [hW'nu] using hmt.symm)).symm
  have heq' : W' = Z' := hZ'.2 W' hW'cl hZ'W' hmt'
  rw [← hW'nu, heq']

/-- Under `ν : S' → S`, `IsSpecial` lifts from `S` to any component `Z'` over `Z`. -/
theorem cover_isSpecial_of_nu {S : SubvarSpace} (G : GeometricVHSSystem S)
    {Z' : G.coverBase.Subvar} (hZ'cl : G.coverBase.isClosed Z')
    (hZ : S.IsSpecial (G.nu Z')) :
    G.coverBase.IsSpecial Z' := by
  have hZ'pre : Z' ∈ (G.preimageInput S.ambientInput).relClosed :=
    (mem_preimage_ambient_iff G).mpr hZ'cl
  refine ⟨hZ'cl, ?_⟩
  intro W' hW'cl hZ'W' hmt'
  have hW'pre : W' ∈ (G.preimageInput S.ambientInput).relClosed :=
    (mem_preimage_ambient_iff G).mpr hW'cl
  have hWcl : S.isClosed (G.nu W') := G.nu_relClosed hW'pre
  have hle : S.le (G.nu Z') (G.nu W') := G.nu_mono hZ'pre hW'pre hZ'W'
  have hmt : S.mtGroup (G.nu W') = S.mtGroup (G.nu Z') :=
    ((G.nu_mtGroup_iff hZ'pre hW'pre hZ'W').mp hmt'.symm).symm
  have heq : G.nu W' = G.nu Z' := hZ.2 (G.nu W') hWcl hle hmt
  by_contra hne
  have hrc : G.coverBase.relClosedIn Z' W' :=
    G.coverBase.relClosedIn_of_le hZ'cl hZ'W' (G.coverBase.le_ambient W')
  have hdim_lt : G.coverBase.dim Z' < G.coverBase.dim W' :=
    G.coverBase.dim_lt_of_relClosed_ne hrc (Ne.symm hne)
  have hdim_eq : G.coverBase.dim W' = G.coverBase.dim Z' := by
    rw [G.nu_dim hW'pre, G.nu_dim hZ'pre, heq]
  omega

/-- Under `ν : S' → S`, properness (`≠ ambient`) transfers in both directions on closed subvarieties. -/
theorem nu_ne_ambient_iff {S : SubvarSpace} (G : GeometricVHSSystem S)
    {Z' : G.coverBase.Subvar} (hZ'cl : G.coverBase.isClosed Z') :
    G.nu Z' ≠ S.ambient ↔ Z' ≠ G.coverBase.ambient := by
  have hZ'pre : Z' ∈ (G.preimageInput S.ambientInput).relClosed :=
    (mem_preimage_ambient_iff G).mpr hZ'cl
  have hAmbPre : G.coverBase.ambient ∈ (G.preimageInput S.ambientInput).relClosed :=
    cover_ambient_mem_preimage G
  constructor
  · intro hne heq
    apply hne
    rw [heq, G.nu_ambient]
  · intro hne heq
    have hdim_lt : G.coverBase.dim Z' < G.coverBase.dim G.coverBase.ambient :=
      G.coverBase.dim_lt_of_relClosed_ne hZ'cl hne
    have hdim_eq : G.coverBase.dim Z' = G.coverBase.dim G.coverBase.ambient := by
      rw [G.nu_dim hZ'pre, G.nu_dim hAmbPre, heq, G.nu_ambient]
    omega

theorem main_atypical_finite_union_proof {S : SubvarSpace} (G : GeometricVHSSystem S) :
    S.IsFiniteUnionOf { Z | S.IsAtypical G.singLocusS Z } := by
  classical
  have hAmbPre : G.coverBase.ambient ∈ (G.preimageInput S.ambientInput).relClosed :=
    cover_ambient_mem_preimage G
  obtain ⟨F', hF'_mem, hF'_cov⟩ := atypical_hodge_locus_finite_union_proof G.cover
  refine ⟨F'.image G.nu, ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_image.mp hW with ⟨W', hW'mem, rfl⟩
    have hAtyp' := hF'_mem W' hW'mem
    rcases hAtyp' with hNum' | hSing'
    · left
      have hW'pre : W' ∈ (G.preimageInput S.ambientInput).relClosed :=
        (mem_preimage_ambient_iff G).mpr hNum'.1.1.1
      have hSp : S.IsSpecial (G.nu W') := nu_isSpecial_of_cover G hNum'.1.1
      have hNe : G.nu W' ≠ S.ambient :=
        (nu_ne_ambient_iff G hNum'.1.1.1).mpr hNum'.1.2
      have hDel : S.deltaDefect (G.nu W') < S.deltaDefect S.ambient := by
        have h1 : G.coverBase.deltaDefect W' = S.deltaDefect (G.nu W') := by
          simp [SubvarSpace.deltaDefect, G.nu_d hW'pre, G.nu_r hW'pre]
        have h2 : G.coverBase.deltaDefect G.coverBase.ambient = S.deltaDefect S.ambient := by
          simp [SubvarSpace.deltaDefect, G.nu_d hAmbPre, G.nu_r hAmbPre, G.nu_ambient]
        linarith [hNum'.2]
      exact ⟨⟨hSp, hNe⟩, hDel⟩
    · right
      have hSp : S.IsSpecial (G.nu W') := nu_isSpecial_of_cover G hSing'.1.1
      have hNe : G.nu W' ≠ S.ambient :=
        (nu_ne_ambient_iff G hSing'.1.1.1).mpr hSing'.1.2
      exact ⟨⟨hSp, hNe⟩, ⟨W', rfl, hSing'.2⟩⟩
  · intro Z hZ
    rcases hZ with hNum | hSing
    · obtain ⟨Z', hZ'pre, hZ'nu⟩ := G.lift_exists (X := S.ambientInput) hNum.1.1.1
      have hZ'cl : G.coverBase.isClosed Z' := (mem_preimage_ambient_iff G).mp hZ'pre
      have hZ'sp : G.coverBase.IsSpecial Z' :=
        cover_isSpecial_of_nu G hZ'cl (by simpa [hZ'nu] using hNum.1.1)
      have hZ'ne : Z' ≠ G.coverBase.ambient :=
        (nu_ne_ambient_iff G hZ'cl).mp (by simpa [hZ'nu] using hNum.1.2)
      have hZ'del : G.coverBase.deltaDefect Z' < G.coverBase.deltaDefect G.coverBase.ambient := by
        have h1 : G.coverBase.deltaDefect Z' = S.deltaDefect Z := by
          simp [SubvarSpace.deltaDefect, G.nu_d hZ'pre, G.nu_r hZ'pre, hZ'nu]
        have h2 : G.coverBase.deltaDefect G.coverBase.ambient = S.deltaDefect S.ambient := by
          simp [SubvarSpace.deltaDefect, G.nu_d hAmbPre, G.nu_r hAmbPre, G.nu_ambient]
        linarith [hNum.2]
      obtain ⟨W', hW'mem, hZ'W'⟩ := hF'_cov Z' (Or.inl ⟨⟨hZ'sp, hZ'ne⟩, hZ'del⟩)
      have hW'cl : G.coverBase.isClosed W' := by
        rcases hF'_mem W' hW'mem with hN | hS
        · exact hN.1.1.1
        · exact hS.1.1.1
      have hW'pre : W' ∈ (G.preimageInput S.ambientInput).relClosed :=
        (mem_preimage_ambient_iff G).mpr hW'cl
      refine ⟨G.nu W', Finset.mem_image_of_mem G.nu hW'mem, ?_⟩
      simpa [hZ'nu] using G.nu_mono hZ'pre hW'pre hZ'W'
    · obtain ⟨Z', hZ'nu, hZ'sing⟩ := hSing.2
      have hZ'cl : G.coverBase.isClosed Z' := G.cover.singPreimage.mem_isClosed hZ'sing
      have hZ'pre : Z' ∈ (G.preimageInput S.ambientInput).relClosed :=
        (mem_preimage_ambient_iff G).mpr hZ'cl
      have hZ'sp : G.coverBase.IsSpecial Z' :=
        cover_isSpecial_of_nu G hZ'cl (by simpa [hZ'nu] using hSing.1.1)
      have hZ'ne : Z' ≠ G.coverBase.ambient :=
        (nu_ne_ambient_iff G hZ'cl).mp (by simpa [hZ'nu] using hSing.1.2)
      obtain ⟨W', hW'mem, hZ'W'⟩ := hF'_cov Z' (Or.inr ⟨⟨hZ'sp, hZ'ne⟩, hZ'sing⟩)
      have hW'cl : G.coverBase.isClosed W' := by
        rcases hF'_mem W' hW'mem with hN | hS
        · exact hN.1.1.1
        · exact hS.1.1.1
      have hW'pre : W' ∈ (G.preimageInput S.ambientInput).relClosed :=
        (mem_preimage_ambient_iff G).mpr hW'cl
      refine ⟨G.nu W', Finset.mem_image_of_mem G.nu hW'mem, ?_⟩
      simpa [hZ'nu] using G.nu_mono hZ'pre hW'pre hZ'W'

theorem main_high_level_algebraic_proof {S : SubvarSpace} (G : GeometricVHSSystem S)
    (hlev : G.levelGeThree) :
    S.IsFiniteUnionOf { Z | S.IsProperSpecial Z } := by
  classical
  obtain ⟨F', hF'_mem, hF'_cov⟩ := high_level_strict_hodge_locus_algebraic_proof G.cover hlev
  refine ⟨F'.image G.nu, ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_image.mp hW with ⟨W', hW'mem, rfl⟩
    have hProp' := hF'_mem W' hW'mem
    exact ⟨nu_isSpecial_of_cover G hProp'.1, (nu_ne_ambient_iff G hProp'.1.1).mpr hProp'.2⟩
  · intro Z hZ
    obtain ⟨Z', hZ'pre, hZ'nu⟩ := G.lift_exists (X := S.ambientInput) hZ.1.1
    have hZ'cl : G.coverBase.isClosed Z' := (mem_preimage_ambient_iff G).mp hZ'pre
    have hZ'sp : G.coverBase.IsSpecial Z' :=
      cover_isSpecial_of_nu G hZ'cl (by simpa [hZ'nu] using hZ.1)
    have hZ'ne : Z' ≠ G.coverBase.ambient :=
      (nu_ne_ambient_iff G hZ'cl).mp (by simpa [hZ'nu] using hZ.2)
    obtain ⟨W', hW'mem, hZ'W'⟩ := hF'_cov Z' ⟨hZ'sp, hZ'ne⟩
    have hW'pre : W' ∈ (G.preimageInput S.ambientInput).relClosed :=
      (mem_preimage_ambient_iff G).mpr (hF'_mem W' hW'mem).1.1
    refine ⟨G.nu W', Finset.mem_image_of_mem G.nu hW'mem, ?_⟩
    simpa [hZ'nu] using G.nu_mono hZ'pre hW'pre hZ'W'

theorem main_defect_inclusion_and_degree_bound_proof {S : SubvarSpace}
    (G : GeometricVHSSystem S) :
    ∃ C : ℕ → ℕ, ∀ X : S.Subvar,
      S.deltaOptima X ⊆ S.eOptima X ∧ S.sigmaE X ≤ (C (S.deg X) : ENat) := by
  obtain ⟨C, hC⟩ := uniform_e_optima_degree_bound_proof G.uniformS
  refine ⟨C, fun X => ⟨?_, hC X⟩⟩
  let Xin := S.asInput X
  let Xpre := G.preimageInput Xin
  intro Z hZ
  -- Lift `Z` to a dominating component `Z'` in the FULL preimage `ν⁻¹(X)`.
  obtain ⟨Z', hZ'pre, hZ'nu⟩ := G.lift_exists (X := Xin) hZ.1
  -- Show `Z'` is `δ`-optimal in `Xpre = ν⁻¹(X)`.
  have hZ'delta : G.coverBase.IsDeltaOptimalIn Xpre Z' := by
    refine ⟨hZ'pre, ?_⟩
    intro W' hW'pre hZ'W' hne'
    have hWX : G.nu W' ∈ Xin.relClosed := G.nu_relClosed hW'pre
    have hZW : S.le Z (G.nu W') := by simpa [hZ'nu] using G.nu_mono hZ'pre hW'pre hZ'W'
    have hZW_ne : Z ≠ G.nu W' := by
      intro heq
      have hrc' : G.coverBase.relClosedIn Z' W' := Xpre.relClosed_of_le hZ'pre hW'pre hZ'W'
      have hdim_lt : G.coverBase.dim Z' < G.coverBase.dim W' :=
        G.coverBase.dim_lt_of_relClosed_ne hrc' hne'
      have hdim_eq : G.coverBase.dim Z' = G.coverBase.dim W' := by
        rw [G.nu_dim hZ'pre, G.nu_dim hW'pre, hZ'nu, heq]
      omega
    have hlt := hZ.2 (G.nu W') hWX hZW hZW_ne
    have h1 : G.coverBase.deltaDefect Z' = S.deltaDefect Z := by
      simp [SubvarSpace.deltaDefect, G.nu_d hZ'pre, G.nu_r hZ'pre, hZ'nu]
    have h2 : G.coverBase.deltaDefect W' = S.deltaDefect (G.nu W') := by
      simp [SubvarSpace.deltaDefect, G.nu_d hW'pre, G.nu_r hW'pre]
    linarith
  -- Apply Lemma 4.1 on the full preimage `Xpre`: `Z'` is `e`-optimal in `Xpre`.
  have hZ'e : G.coverBase.IsEOptimalIn Xpre Z' :=
    delta_optimal_is_e_optimal_proof G.cover Xpre hZ'delta
  -- Descend `e`-optimality to `Z` in `X` via full-preimage finite-flatness lifting.
  refine ⟨hZ.1, ?_⟩
  intro W hWX hZW hZW_ne
  obtain ⟨W', hW'pre, hW'nu, hZ'W'⟩ :=
    G.lift_enlargement (X := Xin) hZ.1 hWX hZW hZ'pre hZ'nu
  have hZ'W'_ne : Z' ≠ W' := by
    intro heq
    apply hZW_ne
    rw [← hZ'nu, heq, hW'nu]
  have hlt' := hZ'e.2 W' hW'pre hZ'W' hZ'W'_ne
  have h1 : G.coverBase.eDefect Z' = S.eDefect Z := by
    simp [SubvarSpace.eDefect, G.nu_d hZ'pre, G.nu_dim hZ'pre, hZ'nu]
  have h2 : G.coverBase.eDefect W' = S.eDefect W := by
    simp [SubvarSpace.eDefect, G.nu_d hW'pre, G.nu_dim hW'pre, hW'nu]
  linarith

end GeometricHodgeZP
