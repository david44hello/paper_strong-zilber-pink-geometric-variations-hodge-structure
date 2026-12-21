-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.GeometricInterfaces
import GeometricHodgeZP.Proofs.HorizontalODE
import GeometricHodgeZP.Proofs.LieAlgebraCore
import GeometricHodgeZP.Proofs.PeriodAndAtypical
import GeometricHodgeZP.Proofs.Uniformity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace GeometricHodgeZP

open scoped BigOperators TensorProduct

theorem hodge_grading_drop_forces_high_eq_proof (s : Finset ℤ) (Δ : ℤ → ℕ)
    (hneg1 : (-1 : ℤ) ∈ s) (hsum : s.sum Δ ≤ Δ (-1)) :
    ∀ i ∈ s, i ≠ -1 → Δ i = 0 := by
  intro i hi hne
  have hsplit : s.sum Δ = Δ (-1) + (s.erase (-1)).sum Δ :=
    (Finset.add_sum_erase s Δ hneg1).symm
  have hrest_zero : (s.erase (-1)).sum Δ = 0 := by omega
  have hi_erase : i ∈ s.erase (-1) := Finset.mem_erase.mpr ⟨hne, hi⟩
  exact Finset.sum_eq_zero_iff.mp hrest_zero i hi_erase

/-- **Section 4.5 hyperplane-cutting induction (Lemma 4.5)**:
Cutting a `b`-dimensional germ `C` (`b ≥ 1`) with `dim (C ∩ E) < b` by `b - 1` general
hyperplanes yields a 1-dimensional curve germ `Γ ≤ C` with `dim (Γ ∩ E) = 0` and `¬ Γ ≤ E`.
Explicitly covers `b = 1` with zero cuts. -/
theorem hyperplane_cut_to_curve_germ_proof {α : Type*} (le : α → α → Prop) (dim : α → ℕ)
    (inter : α → α → α)
    (hle_refl : ∀ A, le A A)
    (hle_trans : ∀ {A B C}, le A B → le B C → le A C)
    (hinter_eq : ∀ {A B}, le A B → inter A B = A)
    (hcut : ∀ {C E}, 2 ≤ dim C → dim (inter C E) < dim C →
      ∃ C', le C' C ∧ dim C' = dim C - 1 ∧ dim (inter C' E) < dim C')
    {C E : α} (hdim : 1 ≤ dim C) (hdrop : dim (inter C E) < dim C) :
    ∃ Γ : α, le Γ C ∧ dim Γ = 1 ∧ dim (inter Γ E) = 0 ∧ ¬ le Γ E := by
  have haux : ∀ (k : ℕ) (A : α), dim A = k + 1 → dim (inter A E) < dim A →
      ∃ Γ : α, le Γ A ∧ dim Γ = 1 ∧ dim (inter Γ E) = 0 ∧ ¬ le Γ E := by
    intro k
    induction k with
    | zero =>
      intro A hdimA hdropA
      have h0 : dim (inter A E) = 0 := by omega
      have hnot : ¬ le A E := by
        intro hle
        rw [hinter_eq hle] at h0
        omega
      exact ⟨A, hle_refl A, hdimA, h0, hnot⟩
    | succ m ih =>
      intro A hdimA hdropA
      obtain ⟨A', hleA', hdimA', hdropA'⟩ := hcut (by omega) hdropA
      have hdimA'_eq : dim A' = m + 1 := by omega
      obtain ⟨Γ, hΓA', hΓ1, hΓ0, hΓnot⟩ := ih A' hdimA'_eq hdropA'
      exact ⟨Γ, hle_trans hΓA' hleA', hΓ1, hΓ0, hΓnot⟩
  exact haux (dim C - 1) C (by omega) hdrop

/-- **Lemma 4.5 (proved via hyperplane-cutting induction + 1D normalization + Griffiths
transversality + Mathlib Grönwall ODE uniqueness)**:
proves `horizZeroGerm Z ≤ preimageDomainGerm Z` with zero ODE-uniqueness assumption, then
applies `special_preimage_germ_le_proof` (CDK + specialness) and `analytic_dim_thm`. -/
theorem special_codimension_le_horizontal_drop_proof {S : SubvarSpace}
    (P : PeriodQuotientSystem S) (Z : S.Subvar) (hZ : S.IsSpecial Z) :
    S.dim S.ambient - S.dim Z ≤ P.h S.ambient - P.h Z := by
  have hHorizInPre : P.germLe (P.horizZeroGerm Z) (P.preimageDomainGerm Z) := by
    by_contra hnot
    obtain ⟨C, hCirred, hC_horiz, hC_not_pre⟩ := P.exists_irred_comp_not_le hnot
    have hdimC_pos : 1 ≤ P.germDim C := by
      by_contra h0
      have hdim0 : P.germDim C = 0 := by omega
      exact hC_not_pre (P.irred_zero_dim_le_preimage hCirred hdim0)
    have hdrop : P.germDim (P.germInter C (P.preimageDomainGerm Z)) < P.germDim C :=
      P.proper_subgerm_dim_lt hCirred hC_not_pre
    obtain ⟨Γ, hΓC, hΓ1, _, hΓnotPre⟩ :=
      hyperplane_cut_to_curve_germ_proof
        (fun A B => P.germLe A B) (fun A => P.germDim A) (fun A B => P.germInter A B)
        P.germLe_refl P.germLe_trans P.germInter_eq_left_of_le P.general_hyperplane_cut
        hdimC_pos hdrop
    have hΓ_horiz : P.germLe Γ (P.horizZeroGerm Z) := P.germLe_trans hΓC hC_horiz
    obtain ⟨γ, hγ_esc⟩ := P.normalize_curve_germ Γ hΓ_horiz hΓ1 hΓnotPre
    obtain ⟨t, ht, hv_ne⟩ := P.curveEscapes_imp_chart_ne_zero hZ γ hγ_esc
    exact hv_ne (horizontal_arc_stays_in_subdomain_proof (P.curveChart hZ γ) t ht)
  have hHorizInZ : P.germLe (P.horizZeroGerm Z) (P.germOf Z Z) :=
    P.germLe_trans hHorizInPre (special_preimage_germ_le_proof P hZ)
  have hdim_horiz : P.germDim (P.horizZeroGerm Z) ≤ S.dim Z := by
    have h1 := P.germDim_mono hHorizInZ
    rwa [P.germDim_of Z Z (S.le_refl Z)] at h1
  have hdim_thm : P.germDim (P.germOf Z S.ambient) ≤
      P.germDim (P.horizZeroGerm Z) + (P.h S.ambient - P.h Z) :=
    P.analytic_dim_thm (P.horiz_cut_out hZ)
  rw [P.germDim_of Z S.ambient (S.le_ambient Z)] at hdim_thm
  omega

/-- **Corollary 4.6**: wired DIRECTLY through Lemma 4.5, Hodge grading drop, complex
conjugation for positive degrees, `hodge_piece_split_of_definite_proof`,
`graded_simple_lie_generated_by_high_degrees_proof`,
`descending_ideal_chain_captures_simple_factor_proof`, `[BKU, §4.4]` monodromy orbit
containment inside `preimageDomainGerm Z`, and Proposition 3.2. -/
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
    -- Prove `gZInterRat Z q = ⊤` for EVERY rational simple factor `q` using BOTH
    -- `LieAlgebraCore` theorems on the exact same `(q, r, realIdeal q r, gZInterRat Z q)`.
    have hall_rat : ∀ q : P.RatSimpleFactor, P.gZInterRat Z q = ⊤ := by
      intro q
      obtain ⟨r, hr3⟩ := hlev q
      let D : RealGradedHodgeLieData (P.RealLie q r) := P.realHodgeData q r hr3
      -- Polarized Hodge-Hermitian splitting proved in `LieAlgebraCore`.
      have hsplit := hodge_piece_split_of_definite_proof D (P.realHodge_pol_definite q r hr3)
      -- Real-simple high-degree generation proved in `LieAlgebraCore`.
      have hK_top : D.highDegSubalgebra = ⊤ :=
        graded_simple_lie_generated_by_high_degrees_proof D hsplit.1 hsplit.2
      -- Every negative piece `i ≤ -2` lies in `gZInterRealC Z q r`.
      have hneg_mem : ∀ (i : ℤ), i ≤ -2 →
          ∀ x ∈ D.piece i, x ∈ P.gZInterRealC Z q r := by
        intro i hi x hx
        rcases P.realHodge_negDeg_mem q r hr3 i hi with hmem | hbot
        · have hne1 : i ≠ -1 := by omega
          have h0 : P.gradeDrop Z i = 0 := hhigh_zero i hmem hne1
          exact P.gZInterRealC_piece_of_drop_zero Z q r hr3 hZ.1 i hmem h0 hx
        · rw [hbot] at hx
          have hx0 : x = 0 := hx
          rw [hx0]
          exact (P.gZInterRealC Z q r).zero_mem
      -- Show `D.highDegSubalgebra ≤ P.gZInterRealC Z q r`, using `complexConj` for `i ≥ 2`.
      have hK_le : D.highDegSubalgebra ≤ P.gZInterRealC Z q r := by
        rw [RealGradedHodgeLieData.highDegSubalgebra, LieSubalgebra.lieSpan_le]
        rintro x ⟨i, hi2, hxi⟩
        by_cases hneg : i ≤ -2
        · exact hneg_mem i hneg x hxi
        · have hpos : 2 ≤ i := by
            rcases lt_or_ge i 0 with hlt | hge0
            · rw [abs_of_neg hlt] at hi2; omega
            · rw [abs_of_nonneg hge0] at hi2; omega
          have hcx_piece : complexConj x ∈ D.piece (-i) := D.conj_piece hxi
          have hcx_mem : complexConj x ∈ P.gZInterRealC Z q r :=
            hneg_mem (-i) (by omega) (complexConj x) hcx_piece
          have hccx := P.gZInterRealC_conj Z q r (complexConj x) hcx_mem
          rwa [complexConj_involutive] at hccx
      -- Hence `gZInterRealC Z q r = ⊤`, so `realIdeal q r ≤ ℝ ⊗_ℚ (gZInterRat Z q)`.
      have hRealC_top : P.gZInterRealC Z q r = ⊤ := by
        rw [hK_top] at hK_le
        exact top_le_iff.mp hK_le
      have hI_le : (P.realIdeal q r : Submodule ℝ (ℝ ⊗[ℚ] P.RatLie q)) ≤
          Submodule.span ℝ (Set.range (fun a : P.gZInterRat Z q => (1 : ℝ) ⊗ₜ[ℚ] (a : P.RatLie q))) := by
        intro x hx
        obtain ⟨v, rfl⟩ := P.realIdeal_le_range q r x hx
        have hv_mem : (1 : ℂ) ⊗ₜ[ℝ] v ∈ P.gZInterRealC Z q r := by
          rw [hRealC_top]; trivial
        exact P.gZInterRealC_real_mem Z q r v hv_mem
      -- Rational descending ideal chain descent proved in `LieAlgebraCore`.
      exact (descending_ideal_chain_captures_simple_factor_proof
        (P.gZInterRat Z q) (P.realIdeal q r) (P.realIdeal_ne_bot q r) hI_le).2
    -- `[BKU, §4.4]` monodromy orbit containment inside `preimageDomainGerm Z` forces `Z = S`.
    have hAmbInPre : P.germLe (P.germOf Z S.ambient) (P.preimageDomainGerm Z) :=
      P.monodromy_orbit_in_preimage Z hZ.1 hall_rat
    have hAmbInZ : P.germLe (P.germOf Z S.ambient) (P.germOf Z Z) :=
      P.germLe_trans hAmbInPre (special_preimage_germ_le_proof P hZ.1)
    have hdim_ge : S.dim S.ambient ≤ S.dim Z := by
      have h1 := P.germDim_mono hAmbInZ
      rw [P.germDim_of Z S.ambient (S.le_ambient Z), P.germDim_of Z Z (S.le_refl Z)] at h1
      exact h1
    have hdim_lt : S.dim Z < S.dim S.ambient := S.dim_lt_of_relClosed_ne hZ.1.1 hZ.2
    omega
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
