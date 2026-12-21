-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.GeometricInterfaces
import GeometricHodgeZP.Proofs.Uniformity
import Mathlib.Tactic.Linarith

@[expose] public section

namespace GeometricHodgeZP

open scoped BigOperators

theorem bku_numerical_atypical_iff_delta_lt_proof (dS rS dZ rZ : ℕ) :
    (dS : ℤ) - (rZ : ℤ) < ((dS : ℤ) - (rS : ℤ)) + ((dS : ℤ) - (dZ : ℤ)) ↔
      (dZ : ℤ) - (rZ : ℤ) < (dS : ℤ) - (rS : ℤ) := by
  omega

/-- Finite-dimension extremality helper on any general locally closed input `X`:
given `Z ∈ X.relClosed` and an integer defect function `f` bounded below by `-(dim S.ambient)`,
there is an enlargement `W ∈ X.relClosed` of `Z` minimizing `f` and maximizing `dim` among
minimizers. -/
theorem exists_optimal_enlargement_in (S : SubvarSpace) (X : LocalClosedInput S) (Z : S.Subvar)
    (hZX : Z ∈ X.relClosed) (f : S.Subvar → ℤ)
    (hf_lb : ∀ W, W ∈ X.relClosed → -(S.dim S.ambient : ℤ) ≤ f W) :
    ∃ W, W ∈ X.relClosed ∧ S.le Z W ∧ f W ≤ f Z ∧
      ∀ W', W' ∈ X.relClosed → S.le W W' → W ≠ W' → f W < f W' := by
  classical
  let shift (W : S.Subvar) : ℕ := (f W + (S.dim S.ambient : ℤ)).toNat
  have hshift_eq : ∀ W, W ∈ X.relClosed → (shift W : ℤ) = f W + (S.dim S.ambient : ℤ) := by
    intro W hWX
    have hnn : 0 ≤ f W + (S.dim S.ambient : ℤ) := by linarith [hf_lb W hWX]
    exact Int.toNat_of_nonneg hnn
  have hExVal : ∃ n : ℕ, ∃ W, W ∈ X.relClosed ∧ S.le Z W ∧ shift W = n :=
    ⟨shift Z, Z, hZX, S.le_refl Z, rfl⟩
  let m := Nat.find hExVal
  have hm_spec : ∃ W, W ∈ X.relClosed ∧ S.le Z W ∧ shift W = m := Nat.find_spec hExVal
  have hm_min : ∀ W, W ∈ X.relClosed → S.le Z W → m ≤ shift W := fun W hWX hZW =>
    Nat.find_min' hExVal ⟨W, hWX, hZW, rfl⟩
  have hExCodim : ∃ c : ℕ, ∃ W, W ∈ X.relClosed ∧ S.le Z W ∧ shift W = m ∧
      S.dim S.ambient - S.dim W = c := by
    obtain ⟨W0, hW0X, hZW0, hW0m⟩ := hm_spec
    exact ⟨S.dim S.ambient - S.dim W0, W0, hW0X, hZW0, hW0m, rfl⟩
  let c := Nat.find hExCodim
  obtain ⟨W, hWX, hZW, hWm, hWc⟩ := Nat.find_spec hExCodim
  have hc_min : ∀ W', W' ∈ X.relClosed → S.le Z W' → shift W' = m →
      c ≤ S.dim S.ambient - S.dim W' :=
    fun W' hW'X hZW' hW'm => Nat.find_min' hExCodim ⟨W', hW'X, hZW', hW'm, rfl⟩
  refine ⟨W, hWX, hZW, ?_, ?_⟩
  · have h1 := hm_min Z hZX (S.le_refl Z)
    have hsW := hshift_eq W hWX
    have hsZ := hshift_eq Z hZX
    omega
  · intro W' hW'X hWW' hne
    have hZW' : S.le Z W' := S.le_trans hZW hWW'
    have hge : m ≤ shift W' := hm_min W' hW'X hZW'
    have hne_m : shift W' ≠ m := by
      intro heq
      have hc' : c ≤ S.dim S.ambient - S.dim W' := hc_min W' hW'X hZW' heq
      have hrcWW' : S.relClosedIn W W' := X.relClosed_of_le hWX hW'X hWW'
      have hdim_lt : S.dim W < S.dim W' := S.dim_lt_of_relClosed_ne hrcWW' hne
      have hdim_W' : S.dim W' ≤ S.dim S.ambient := S.dim_mono (S.le_ambient W')
      omega
    have hgt : m < shift W' := Nat.lt_of_le_of_ne hge (Ne.symm hne_m)
    have hsW := hshift_eq W hWX
    have hsW' := hshift_eq W' hW'X
    omega

/-- Helper: every special subvariety in a closed algebraic subset `B` is contained in a
maximal special subvariety in `B` (by maximizing `dim` up to `dim S.ambient`). -/
theorem exists_maximal_special_in (S : SubvarSpace) (B : ClosedAlgSubset S)
    {Z : S.Subvar} (hZsp : S.IsSpecial Z) (hZB : Z ∈ B.mem) :
    ∃ W, S.IsMaximalSpecialIn B.mem W ∧ S.le Z W := by
  classical
  have hEx : ∃ c : ℕ, ∃ W, S.IsSpecial W ∧ W ∈ B.mem ∧ S.le Z W ∧
      S.dim S.ambient - S.dim W = c :=
    ⟨S.dim S.ambient - S.dim Z, Z, hZsp, hZB, S.le_refl Z, rfl⟩
  let c := Nat.find hEx
  obtain ⟨W, hWsp, hWB, hZW, hWc⟩ := Nat.find_spec hEx
  refine ⟨W, ⟨hWsp, hWB, ?_⟩, hZW⟩
  intro W' hW'sp hW'B hWW'
  by_contra hne
  have hne' : W ≠ W' := Ne.symm hne
  have hrc : S.relClosedIn W W' := S.relClosedIn_of_le hWsp.1 hWW' (S.le_ambient W')
  have hdim_lt : S.dim W < S.dim W' := S.dim_lt_of_relClosed_ne hrc hne'
  have hdim_le : S.dim W' ≤ S.dim S.ambient := S.dim_mono (S.le_ambient W')
  have hc_le : c ≤ S.dim S.ambient - S.dim W' :=
    Nat.find_min' hEx ⟨W', hW'sp, hW'B, S.le_trans hZW hWW', rfl⟩
  omega

/-- **Lemma 4.1 (proved from BBT 2022 + Chevalley + Noetherian component separation +
Fiber Dimension Theorem)**: for every irreducible component `W` of `T ∩ p⁻¹(\overline{p(Z)})`
containing `Z`, we prove `r(W) = r(Z)` and `d(W) = d(Z)` (hence `δ(W) = δ(Z)` and `W = Z`
by `δ`-optimality), then compare fiber germs at a general point `z ∈ Z` to obtain
`f(T) ≤ f(Z)` and `e(Z) < e(T)`. -/
theorem delta_optimal_is_e_optimal_proof {S : SubvarSpace} (P : PeriodQuotientSystem S)
    (X : LocalClosedInput S) :
    S.deltaOptimaIn X ⊆ S.eOptimaIn X := by
  intro Z hZ
  refine ⟨hZ.1, ?_⟩
  intro T hTX hZT hZT_ne
  have hdelta_lt : S.deltaDefect Z < S.deltaDefect T := hZ.2 T hTX hZT hZT_ne
  -- Step 1: Every component `W` of `T ∩ p⁻¹(\overline{p(Z)})` containing `Z` equals `Z`.
  have hAllEq : ∀ W ∈ P.pullbackComps X Z T, S.le Z W → W = Z := by
    intro W hWcomp hZW
    obtain ⟨hWX, _, himgWleZ⟩ := P.pullbackComps_spec X Z T hZ.1 hTX hZT W hWcomp
    have himgZleW := P.pClosure_mono hZW
    -- Prove `r(W) = r(Z)` from `pClosure Z ≤ pClosure W ≤ pClosure Z`.
    have hrW : S.r W = S.r Z := by
      rw [P.r_eq_imgDim W, P.r_eq_imgDim Z]
      exact le_antisymm (P.imgDim_mono himgWleZ) (P.imgDim_mono himgZleW)
    -- Prove `d(W) = d(Z)` from Chevalley Hodge-generic point + BBT period equality + `d_mono`.
    obtain ⟨w, z, hwW, hzZ, hdw, hpEq⟩ :=
      P.chevalley_hodge_generic_over_Z X Z T hZ.1 hTX hZT W hWcomp himgZleW himgWleZ
    have hdW_le : S.d W ≤ S.d Z := by
      calc S.d W = P.dPt w := hdw.symm
        _ = P.dPt z := P.dPt_eq_of_pPt_eq hpEq
        _ ≤ S.d Z := P.d_ge_dPt Z z hzZ
    have hdW : S.d W = S.d Z := le_antisymm hdW_le (S.d_mono hZW)
    -- Thus `δ(W) = δ(Z)`, so `δ`-optimality of `Z` forces `W = Z`.
    by_contra hne
    have hlt := hZ.2 W hWX hZW (Ne.symm hne)
    dsimp only [SubvarSpace.deltaDefect] at hlt
    omega
  -- Step 2: `Z` itself belongs to `pullbackComps X Z T` (using `pullbackComps_covers_Z`),
  -- so at a general point `z ∈ Z`, the fiber germ of `p|_T` equals that of `p|_Z`.
  obtain ⟨W₀, hW₀comp, hZW₀⟩ := P.pullbackComps_covers_Z X Z T hZ.1 hTX hZT
  have hZ_in_comps : Z ∈ P.pullbackComps X Z T := (hAllEq W₀ hW₀comp hZW₀) ▸ hW₀comp
  obtain ⟨z, hzZ, hgerm_eq, hgerm_dimZ⟩ :=
    P.general_pt_fiber_germ_eq X Z T hZ.1 hTX hZT hZ_in_comps hAllEq
  have hzT : P.memPt z T := P.memPt_mono hZT hzZ
  -- Step 3: Textbook Fiber Dimension Theorem gives `f(T) ≤ f(Z)`.
  have hfib : S.fiberDim T ≤ S.fiberDim Z := by
    calc S.fiberDim T ≤ P.fiberGermDim (P.fiberGermOf T z) := P.fiber_dim_thm T z hzT
      _ = P.fiberGermDim (P.fiberGermOf Z z) := by rw [hgerm_eq]
      _ = S.fiberDim Z := hgerm_dimZ
  -- Step 4: `e(Z) = δ(Z) - f(Z) < δ(T) - f(T) = e(T)`.
  have hrZ : S.r Z ≤ S.dim Z := S.r_le_dim Z
  have hrT : S.r T ≤ S.dim T := S.r_le_dim T
  dsimp only [SubvarSpace.eDefect, SubvarSpace.deltaDefect, SubvarSpace.fiberDim] at hdelta_lt hfib ⊢
  omega

/-- **Section 4.3 (proved from CDK 1995 Theorem 1.1 + detecting-tuple `mtLe` + specialness)**:
for a special subvariety `Z`, the local preimage germ of `D_Z` at a very general smooth point
of `Z` is contained in `germOf Z Z`. -/
theorem special_preimage_germ_le_proof {S : SubvarSpace} (P : PeriodQuotientSystem S)
    {Z : S.Subvar} (hZ : S.IsSpecial Z) :
    P.germLe (P.preimageDomainGerm Z) (P.germOf Z Z) := by
  by_contra hnot
  obtain ⟨C, hCirred, hCpre, hCnotZ⟩ := P.exists_irred_comp_not_le hnot
  obtain ⟨W, hWcl, hZW, hmtWleZ, hCW⟩ := P.cdk_preimage_comp_le_subvar Z C hCirred hCpre
  have hmtEq : S.mtGroup W = S.mtGroup Z := P.mtLe_antisymm hmtWleZ (P.mtLe_mono hZW)
  have hWZ : W = Z := hZ.2 W hWcl hZW hmtEq
  exact hCnotZ (hWZ ▸ hCW)

/-- Non-circular derivation of Lemma 4.2 from `domain_defining_system`,
`special_preimage_germ_le_proof` (CDK + specialness), and the general `analytic_dim_thm`. -/
theorem special_codimension_le_orbit_drop_proof {S : SubvarSpace} (P : PeriodQuotientSystem S)
    (Z U : S.Subvar) (hZ : S.IsSpecial Z) (hU : S.isClosed U) (hZU : S.le Z U) :
    S.dim U - S.dim Z ≤ S.d U - S.d Z := by
  obtain ⟨branch, zeroGerm, hbr_dim, hcut, hzero_le⟩ := P.domain_defining_system Z U hZ hU hZU
  have hle_Z : P.germLe zeroGerm (P.germOf Z Z) :=
    P.germLe_trans hzero_le (special_preimage_germ_le_proof P hZ)
  have hdim_zero : P.germDim zeroGerm ≤ S.dim Z := by
    have h1 := P.germDim_mono hle_Z
    rwa [P.germDim_of Z Z (S.le_refl Z)] at h1
  have hdim_thm : P.germDim branch ≤ P.germDim zeroGerm + (S.d U - S.d Z) :=
    P.analytic_dim_thm hcut
  omega

theorem maximal_special_in_closed_finite_and_optimal_proof {S : SubvarSpace}
    (P : PeriodQuotientSystem S) (B : ClosedAlgSubset S) :
    { Z | S.IsMaximalSpecialIn B.mem Z }.Finite ∧
    ∀ Z, S.IsMaximalSpecialIn B.mem Z →
      ∀ Y ∈ B.components, S.le Z Y → S.IsEOptimal Y Z := by
  have hOpt : ∀ Z, S.IsMaximalSpecialIn B.mem Z →
      ∀ Y ∈ B.components, S.le Z Y → S.IsEOptimal Y Z := by
    intro Z hZ Y hY hZY
    have hZrc : S.relClosedIn Z Y := S.relClosedIn_of_le hZ.1.1 hZY (S.le_ambient Y)
    refine ⟨hZrc, ?_⟩
    intro W hWY hZW hZW_ne
    have hWcl : S.isClosed W := S.relClosedIn_trans hWY (B.mem_isClosed (B.comp_mem Y hY))
    have hWB : W ∈ B.mem := B.mem_downward (B.comp_mem Y hY) hWcl (S.relClosedIn_le hWY)
    have hWnotSp : ¬ S.IsSpecial W := by
      intro hWsp
      exact hZW_ne (hZ.2.2 W hWsp hWB hZW).symm
    have hExU : ∃ U, S.isClosed U ∧ S.le W U ∧ S.mtGroup U = S.mtGroup W ∧ U ≠ W := by
      by_contra hno
      push Not at hno
      exact hWnotSp ⟨hWcl, hno⟩
    obtain ⟨U, hUcl, hWU, hUmt, hUW_ne⟩ := hExU
    have hdUW : S.d U = S.d W := S.mtGroup_eq_imp_d_eq hUmt
    have hZU : S.le Z U := S.le_trans hZW hWU
    have hcodim : S.dim U - S.dim Z ≤ S.d U - S.d Z :=
      special_codimension_le_orbit_drop_proof P Z U hZ.1 hUcl hZU
    have hWrcU : S.relClosedIn W U := S.relClosedIn_of_le hWcl hWU (S.le_ambient U)
    have hdimWU : S.dim W < S.dim U := S.dim_lt_of_relClosed_ne hWrcU (Ne.symm hUW_ne)
    have hdimZW : S.dim Z ≤ S.dim W := S.dim_mono hZW
    have hdZW : S.d Z ≤ S.d W := S.d_mono hZW
    dsimp only [SubvarSpace.eDefect]
    omega
  refine ⟨?_, hOpt⟩
  obtain ⟨C, hC⟩ := uniform_e_optima_degree_bound_proof P.uniformBound
  have hSub : { Z | S.IsMaximalSpecialIn B.mem Z } ⊆ ⋃ Y ∈ B.components, S.eOptima Y := by
    intro Z hZ
    obtain ⟨Y, hY, hZY⟩ := B.mem_covered hZ.2.1
    exact Set.mem_biUnion hY (hOpt Z hZ Y hY hZY)
  have hUnionFin : (⋃ Y ∈ B.components, S.eOptima Y).Finite := by
    refine B.components.finite_toSet.biUnion fun Y _ => ?_
    exact finite_of_sigmaEIn_le_nat S (S.asInput Y) (hC Y)
  exact hUnionFin.subset hSub

theorem atypical_hodge_locus_finite_union_proof {S : SubvarSpace}
    (P : PeriodQuotientSystem S) :
    S.IsFiniteUnionOf { Z | S.IsAtypical P.singPreimage.mem Z } := by
  classical
  obtain ⟨C, hC⟩ := uniform_e_optima_degree_bound_proof P.uniformBound
  have hEFin : (S.eOptima S.ambient).Finite :=
    finite_of_sigmaEIn_le_nat S S.ambientInput (hC S.ambient)
  have hDeltaFin : (S.deltaOptima S.ambient).Finite :=
    hEFin.subset (delta_optimal_is_e_optimal_proof P S.ambientInput)
  let F_num : Finset S.Subvar :=
    hDeltaFin.toFinset.filter (fun W => S.IsNumAtypical W)
  have hSingMaxFin : { Z | S.IsMaximalSpecialIn P.singPreimage.mem Z }.Finite :=
    (maximal_special_in_closed_finite_and_optimal_proof P P.singPreimage).1
  let F_sing : Finset S.Subvar := hSingMaxFin.toFinset
  refine ⟨F_num ∪ F_sing, ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_union.mp hW with hWn | hWs
    · exact Or.inl (Finset.mem_filter.mp hWn).2
    · have hMax : S.IsMaximalSpecialIn P.singPreimage.mem W := hSingMaxFin.mem_toFinset.mp hWs
      have hne : W ≠ S.ambient := fun heq => P.singPreimage_proper (heq ▸ hMax.2.1)
      exact Or.inr ⟨⟨hMax.1, hne⟩, hMax.2.1⟩
  · intro Z hZ
    rcases hZ with hNum | hSing
    · have hlb : ∀ W, W ∈ S.ambientInput.relClosed →
          -(S.dim S.ambient : ℤ) ≤ S.deltaDefect W := by
        intro W _
        have hr : S.r W ≤ S.dim S.ambient := le_trans (S.r_le_dim W) (S.dim_mono (S.le_ambient W))
        dsimp only [SubvarSpace.deltaDefect]
        omega
      obtain ⟨W, hWcl, hZW, hWle, hWopt⟩ :=
        exists_optimal_enlargement_in S S.ambientInput Z hNum.1.1.1 S.deltaDefect hlb
      have hWdelta : S.IsDeltaOptimal S.ambient W := ⟨hWcl, hWopt⟩
      have hWlt : S.deltaDefect W < S.deltaDefect S.ambient := lt_of_le_of_lt hWle hNum.2
      have hWne : W ≠ S.ambient := fun heq => by rw [heq] at hWlt; exact lt_irrefl _ hWlt
      have hWsp : S.IsSpecial W := by
        refine ⟨hWcl, ?_⟩
        intro W' hW'cl hWW' hmt
        by_contra hne
        have hlt := hWopt W' hW'cl hWW' (Ne.symm hne)
        have hd : S.d W' = S.d W := S.mtGroup_eq_imp_d_eq hmt
        have hr : S.r W ≤ S.r W' := S.r_mono hWW'
        dsimp only [SubvarSpace.deltaDefect] at hlt
        omega
      have hWmem : W ∈ F_num :=
        Finset.mem_filter.mpr ⟨hDeltaFin.mem_toFinset.mpr hWdelta, ⟨⟨hWsp, hWne⟩, hWlt⟩⟩
      exact ⟨W, Finset.mem_union_left F_sing hWmem, hZW⟩
    · obtain ⟨W, hWmax, hZW⟩ := exists_maximal_special_in S P.singPreimage hSing.1.1 hSing.2
      exact ⟨W, Finset.mem_union_right F_num (hSingMaxFin.mem_toFinset.mpr hWmax), hZW⟩

end GeometricHodgeZP
