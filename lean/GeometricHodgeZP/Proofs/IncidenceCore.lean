-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.GeometricInterfaces
import GeometricHodgeZP.Proofs.HodgeProjection
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace GeometricHodgeZP

open scoped BigOperators

/-- **Section 3.1 telescoping core of Lemma 3.1 (with monotonicity `dP 0 ≤ dT 0`)**:
summing `t + 1` strict increment gains over a parameter space of dimension at most `t`
forces `e(P_{t+1}) < e(T)`. -/
theorem incidence_telescoping_contradiction_proof (t : ℕ)
    (dT dimT dP dimP : Fin (t + 2) → ℕ)
    (h_dimT0 : dimT 0 ≤ t)
    (h_dimP0 : dimP 0 = 0)
    (h_d0_mono : dP 0 ≤ dT 0)
    (h_step : ∀ i : Fin (t + 1),
      ((dT i.succ : ℤ) - (dT i.castSucc : ℤ)) -
        ((dP i.succ : ℤ) - (dP i.castSucc : ℤ)) ≥
        1 + ((dimT i.succ : ℤ) - (dimT i.castSucc : ℤ)) -
          ((dimP i.succ : ℤ) - (dimP i.castSucc : ℤ))) :
    (dP (Fin.last (t + 1)) : ℤ) - (dimP (Fin.last (t + 1)) : ℤ) <
      (dT (Fin.last (t + 1)) : ℤ) - (dimT (Fin.last (t + 1)) : ℤ) := by
  have hbound : ∀ (k : ℕ) (hk : k < t + 2),
      ((dT ⟨k, hk⟩ : ℤ) - (dimT ⟨k, hk⟩ : ℤ)) -
        ((dP ⟨k, hk⟩ : ℤ) - (dimP ⟨k, hk⟩ : ℤ)) ≥ (k : ℤ) - (dimT 0 : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (⟨0, by omega⟩ : Fin (t + 2)) = 0 := rfl
      rw [h0, h_dimP0]
      have hd0z : (dP 0 : ℤ) ≤ (dT 0 : ℤ) := Int.ofNat_le.mpr h_d0_mono
      linarith
    | succ j ih =>
      intro hj_lt
      have hj_lt' : j < t + 1 := Nat.lt_of_succ_lt_succ hj_lt
      have ihj := ih (Nat.lt_trans hj_lt' (Nat.lt_succ_self (t + 1)))
      have hs := h_step ⟨j, hj_lt'⟩
      have hcast : (⟨j, hj_lt'⟩ : Fin (t + 1)).castSucc =
          ⟨j, Nat.lt_trans hj_lt' (Nat.lt_succ_self _)⟩ := rfl
      have hsucc : (⟨j, hj_lt'⟩ : Fin (t + 1)).succ = ⟨j + 1, hj_lt⟩ := rfl
      rw [hcast, hsucc] at hs
      push_cast
      linarith
  have hlast := hbound (t + 1) (Nat.lt_succ_self (t + 1))
  have hfin : (⟨t + 1, Nat.lt_succ_self (t + 1)⟩ : Fin (t + 2)) = Fin.last (t + 1) := rfl
  rw [hfin] at hlast
  have hdimz : (dimT 0 : ℤ) ≤ (t : ℤ) := Int.ofNat_le.mpr h_dimT0
  push_cast at hlast
  linarith

/-- **Section 3.1 open restriction (general locally closed inputs)**:
Relative closure embeds `O_e(U)` into `O_e(X)` and satisfies `Σ(U) ≤ Σ(X)`. -/
theorem open_restriction_e_optimal_and_sigma_le_proof (S : SubvarSpace) (U X : LocalClosedInput S)
    (R : OpenRestrictionData S U X) :
    (∀ Z, S.IsEOptimalIn U Z → S.IsEOptimalIn X (R.closureInX Z)) ∧
    S.sigmaEIn U ≤ S.sigmaEIn X := by
  have hopt : ∀ Z, S.IsEOptimalIn U Z → S.IsEOptimalIn X (R.closureInX Z) := by
    intro Z hZ
    refine ⟨R.closure_relClosed hZ.1, fun W hWX hle hne => ?_⟩
    have hW_rc : R.restrictToU W ∈ U.relClosed := R.restrict_relClosed hZ.1 hWX hle
    have hW_le : S.le Z (R.restrictToU W) := R.restrict_le hZ.1 hWX hle
    have hW_ne : Z ≠ R.restrictToU W := R.restrict_ne hZ.1 hWX hle hne
    have hlt := hZ.2 (R.restrictToU W) hW_rc hW_le hW_ne
    simp only [SubvarSpace.eDefect] at hlt ⊢
    rw [R.closure_d hZ.1, R.closure_dim hZ.1,
      ← R.restrict_d hZ.1 hWX hle, ← R.restrict_dim hZ.1 hWX hle]
    exact hlt
  refine ⟨hopt, ?_⟩
  classical
  rw [SubvarSpace.sigmaEIn]
  refine iSup₂_le fun F hF => ?_
  let F' : Finset S.Subvar := F.image R.closureInX
  have hF' : ∀ W ∈ F', S.IsEOptimalIn X W := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨Z, hZF, rfl⟩
    exact hopt Z (hF Z hZF)
  have hsum_eq : F'.sum S.deg = F.sum S.deg := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun Z hZF => R.closure_deg (hF Z hZF).1
    · intro Z₁ hZ₁ Z₂ hZ₂ heq
      exact R.closure_injective (hF Z₁ hZ₁).1 (hF Z₂ hZ₂).1 heq
  rw [← hsum_eq]
  exact le_iSup₂_of_le F' hF' le_rfl

/-- Every relatively closed subvariety of a general locally closed container `X` enlarges to an
`e`-optimal subvariety of `X` with no larger `e`-defect. -/
private lemma exists_eOptimalIn_enlargement (R : SubvarSpace) (X : LocalClosedInput R) :
    ∀ W : R.Subvar, W ∈ X.relClosed →
      ∃ T : R.Subvar, R.IsEOptimalIn X T ∧ R.le W T ∧ R.eDefect T ≤ R.eDefect W := by
  have haux : ∀ (k : ℕ) (W : R.Subvar),
      W ∈ X.relClosed → R.dim R.ambient - R.dim W ≤ k →
      ∃ T : R.Subvar, R.IsEOptimalIn X T ∧ R.le W T ∧ R.eDefect T ≤ R.eDefect W := by
    intro k
    induction k with
    | zero =>
      intro W hW hk
      refine ⟨W, ⟨hW, fun W' hW' hle hne => ?_⟩, R.le_refl W, le_rfl⟩
      exfalso
      have hrc : R.relClosedIn W W' := X.relClosed_of_le hW hW' hle
      have hlt : R.dim W < R.dim W' := R.dim_lt_of_relClosed_ne hrc hne
      have hle_amb : R.dim W' ≤ R.dim R.ambient := R.dim_mono (R.le_ambient W')
      omega
    | succ m ih =>
      intro W hW hk
      by_cases hopt : R.IsEOptimalIn X W
      · exact ⟨W, hopt, R.le_refl W, le_rfl⟩
      · simp only [SubvarSpace.IsEOptimalIn, hW, true_and, not_forall, not_lt] at hopt
        rcases hopt with ⟨W', hW', hle, hne, hdef⟩
        have hrc : R.relClosedIn W W' := X.relClosed_of_le hW hW' hle
        have hlt : R.dim W < R.dim W' := R.dim_lt_of_relClosed_ne hrc hne
        have hle_amb : R.dim W' ≤ R.dim R.ambient := R.dim_mono (R.le_ambient W')
        obtain ⟨T, hTopt, hW'T, hTdef⟩ := ih W' hW' (by omega)
        exact ⟨T, hTopt, R.le_trans hle hW'T, le_trans hTdef hdef⟩
  intro W hW
  exact haux (R.dim R.ambient - R.dim W) W hW le_rfl

/-- If `R.sigmaEIn X` is finite (`≤ M`), then `R.eOptimaIn X` is a finite set. -/
private lemma finite_eOptimaIn_of_sigmaEIn_le (R : SubvarSpace) (X : LocalClosedInput R) {M : ℕ}
    (hM : R.sigmaEIn X ≤ (M : ENat)) :
    (R.eOptimaIn X).Finite := by
  by_contra hinf
  have hinf' : (R.eOptimaIn X).Infinite := hinf
  obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq (M + 1)
  have hFopt : ∀ T ∈ F, R.IsEOptimalIn X T := fun T hT => hFsub hT
  have hcard_le_sum : F.card ≤ F.sum R.deg := by
    calc
      F.card = F.sum (fun _ => 1) := by simp
      _ ≤ F.sum R.deg := Finset.sum_le_sum fun T _ => R.deg_pos T
  have hsum_le : ((F.sum R.deg : ℕ) : ENat) ≤ (M : ENat) :=
    le_trans (le_iSup₂_of_le F hFopt le_rfl) hM
  have hsum_nat : F.sum R.deg ≤ M := Nat.cast_le.mp hsum_le
  omega

/-- **Lemma 3.1 (One section for a whole fiber, general empty/reducible inputs)**:
Uses finite-list-scoped jointly very general point choice (`finite_list_joint_sample`),
proves `d({b_i} × Z_i) = d(P_{i+1})` by monotonicity, and derives the double projection
increment inequality `Δ_i(T) - Δ_i(P) ≥ d({b_i} × W) - d({b_i} × Z_i) ≥ d(W) - d(Z_i)`
directly from `projection_increment_of_strict_hodge_proj_proof`. -/
theorem common_section_fiber_bound_proof {S : SubvarSpace} {t : ℕ}
    {R : Fin (t + 2) → SubvarSpace}
    {R_last_input : LocalClosedInput (R (Fin.last (t + 1)))}
    (F : IncidenceFamily S t R R_last_input) :
    S.sigmaEIn F.Yb ≤ (R (Fin.last (t + 1))).sigmaEIn R_last_input := by
  classical
  let R_last : SubvarSpace := R (Fin.last (t + 1))
  cases hsig : R_last.sigmaEIn R_last_input with
  | top => exact le_top
  | coe M =>
    have hO_fin : (R_last.eOptimaIn R_last_input).Finite :=
      finite_eOptimaIn_of_sigmaEIn_le R_last R_last_input (by rw [hsig])
    let O_R : Finset R_last.Subvar := hO_fin.toFinset
    have hO_mem : ∀ T, T ∈ O_R ↔ R_last.IsEOptimalIn R_last_input T := fun T =>
      hO_fin.mem_toFinset
    have hO_sum_le : ((O_R.sum R_last.deg : ℕ) : ENat) ≤ (M : ENat) := by
      rw [← hsig]
      exact le_iSup₂_of_le O_R (fun T hT => (hO_mem T).mp hT) le_rfl
    rw [SubvarSpace.sigmaEIn]
    refine iSup₂_le fun G hG => ?_
    suffices hdeg : G.sum S.deg ≤ O_R.sum R_last.deg by
      exact le_trans (Nat.cast_le.mpr hdeg) hO_sum_le
    -- Obtain the finite-list-scoped jointly very general point selector for `G`.
    obtain ⟨stepPt, hsample⟩ := F.finite_list_joint_sample G (fun Z hZ => (hG Z hZ).1)
    -- Claim: there exists one `(i, z)` such that every `Z ∈ G` occurs in `F.fiberComps i T z`
    -- for some `T ∈ O_R`.
    have hcommon : ∃ (i : Fin (t + 1)) (z : F.Pt i.castSucc),
        ∀ Z ∈ G, ∃ T ∈ O_R, Z ∈ F.fiberComps i T z := by
      by_contra hno
      push Not at hno
      choose miss hmiss_mem hmiss_not using hno
      let buildPt : ∀ (k : ℕ) (hk : k < t + 2), F.Pt ⟨k, hk⟩ := fun k =>
        Nat.rec
          (motive := fun n => ∀ hn : n < t + 2, F.Pt ⟨n, hn⟩)
          (fun _ => F.initPt)
          (fun j ih hj =>
            have hj' : j < t + 1 := Nat.lt_of_succ_lt_succ hj
            let z := ih (Nat.lt_trans hj' (Nat.lt_succ_self (t + 1)))
            stepPt ⟨j, hj'⟩ z (miss ⟨j, hj'⟩ z))
          k
      let pts : ∀ j : Fin (t + 2), F.Pt j := fun j => buildPt j.1 j.2
      let seq : Fin (t + 1) → S.Subvar := fun i => miss i (pts i.castSucc)
      have hpts0 : pts 0 = F.initPt := rfl
      have hpts_succ : ∀ i : Fin (t + 1), pts i.succ = stepPt i (pts i.castSucc) (seq i) := by
        intro ⟨j, hj⟩
        rfl
      have hseq_G : ∀ i : Fin (t + 1), seq i ∈ G := fun i => hmiss_mem i (pts i.castSucc)
      have hseq_opt : ∀ i : Fin (t + 1), S.IsEOptimalIn F.Yb (seq i) := fun i => hG (seq i) (hseq_G i)
      have hseq_rc : ∀ i : Fin (t + 1), seq i ∈ F.Yb.relClosed := fun i => (hseq_opt i).1
      have hseq_miss : ∀ (i : Fin (t + 1)) (T : R_last.Subvar), T ∈ O_R →
          seq i ∉ F.fiberComps i T (pts i.castSucc) := fun i T hT =>
        hmiss_not i (pts i.castSucc) T hT
      obtain ⟨hpt_slice, hpt_d⟩ := hsample seq pts hseq_G hpts0 hpts_succ
      -- Enlarge `P_{t+1}` inside `R_last_input` to an `e`-optimal `T ∈ O_R`.
      let P_last := F.prodSubvar seq (Fin.last (t + 1))
      have hP_rc : P_last ∈ R_last_input.relClosed :=
        F.prod_relClosed_last seq hseq_rc
      obtain ⟨T, hTopt, hPleT, hTe_le⟩ :=
        exists_eOptimalIn_enlargement R_last R_last_input P_last hP_rc
      have hT_mem : T ∈ O_R := (hO_mem T).mpr hTopt
      -- Define the dimension and flag-orbit sequences along `0, ..., t + 1`.
      let dT : Fin (t + 2) → ℕ := fun j => (R j).d (F.projIter j T)
      let dimT : Fin (t + 2) → ℕ := fun j => (R j).dim (F.projIter j T)
      let dP : Fin (t + 2) → ℕ := fun j => (R j).d (F.prodSubvar seq j)
      let dimP : Fin (t + 2) → ℕ := fun j => (R j).dim (F.prodSubvar seq j)
      have h_dimT0 : dimT 0 ≤ t := F.dim_R0_le (F.projIter 0 T)
      have h_dimP0 : dimP 0 = 0 := F.prod_dim_zero seq hseq_rc
      have h_d0_mono : dP 0 ≤ dT 0 :=
        (R 0).d_mono (F.proj_mono seq T hseq_rc hPleT 0)
      have h_step : ∀ i : Fin (t + 1),
          ((dT i.succ : ℤ) - (dT i.castSucc : ℤ)) -
            ((dP i.succ : ℤ) - (dP i.castSucc : ℤ)) ≥
            1 + ((dimT i.succ : ℤ) - (dimT i.castSucc : ℤ)) -
              ((dimP i.succ : ℤ) - (dimP i.castSucc : ℤ)) := by
        intro i
        have hslice_le_P : (R i.succ).le (F.slice i (pts i.castSucc) (seq i))
            (F.prodSubvar seq i.succ) := (hpt_slice i).2
        have hP_le_T : (R i.succ).le (F.prodSubvar seq i.succ) (F.projIter i.succ T) :=
          F.proj_mono seq T hseq_rc hPleT i.succ
        have hslice_le_T : (R i.succ).le (F.slice i (pts i.castSucc) (seq i))
            (F.projIter i.succ T) := (R i.succ).le_trans hslice_le_P hP_le_T
        -- Step A: Fiber component `W` of `T_{i+1}(b_i)` containing `seq i` (fiber dim bound).
        obtain ⟨W, hW_comp, hW_rc, hseq_le_W, hsliceW_le_T, hdim_fiber⟩ :=
          F.fiber_component_of_slice i (pts i.castSucc) (seq i) T (hseq_rc i) hTopt.1 hslice_le_T
        have hseq_ne_W : seq i ≠ W := by
          intro heq
          apply hseq_miss i T hT_mem
          rwa [heq]
        have hopt_lt : S.eDefect (seq i) < S.eDefect W :=
          (hseq_opt i).2 W hW_rc hseq_le_W hseq_ne_W
        simp only [SubvarSpace.eDefect] at hopt_lt
        -- Step B: Prove `d({b_i} × seq i) = d(P_{i+1})` by monotonicity from `d({b_{i+1}}) = d(P_{i+1})`.
        have hd_slice_eq : (R i.succ).d (F.slice i (pts i.castSucc) (seq i)) = dP i.succ := by
          apply le_antisymm
          · exact (R i.succ).d_mono hslice_le_P
          · dsimp only [dP]
            rw [← hpt_d i.succ]
            exact (R i.succ).d_mono (hpt_slice i).1
        -- Step C: First application of Equation (1) (prefix projection `R_{i+1} → R_i`).
        obtain ⟨hPref⟩ := F.prefix_proj_hodge i (pts i.castSucc) W T hsliceW_le_T
        have hinc1 := (projection_increment_of_strict_hodge_proj_proof hPref).2.2.2
        rw [hpt_d i.castSucc] at hinc1
        -- Step D: Second application of Equation (1) (last-coordinate projection `R_{i+1} → S`).
        obtain ⟨hLast⟩ := F.last_proj_hodge i (pts i.castSucc) (seq i) W hseq_le_W
        have hinc2 := (projection_increment_of_strict_hodge_proj_proof hLast).2.2.2
        rw [hd_slice_eq] at hinc2
        -- Combine double projection increment + optimality + fiber dimension bound.
        have hdimP_eq : dimP i.succ = dimP i.castSucc + S.dim (seq i) :=
          F.prod_dim_succ seq hseq_rc i
        have hdimT_z : (dimT i.succ : ℤ) ≤ (dimT i.castSucc : ℤ) + (S.dim W : ℤ) := by
          exact_mod_cast hdim_fiber
        have hdimP_z : (dimP i.succ : ℤ) = (dimP i.castSucc : ℤ) + (S.dim (seq i) : ℤ) := by
          exact_mod_cast hdimP_eq
        change ((R i.succ).d (F.slice i (pts i.castSucc) W) : ℤ) - (dP i.castSucc : ℤ) ≤
          (dT i.succ : ℤ) - (dT i.castSucc : ℤ) at hinc1
        change (dP i.succ : ℤ) - (S.d (seq i) : ℤ) ≤
          ((R i.succ).d (F.slice i (pts i.castSucc) W) : ℤ) - (S.d W : ℤ) at hinc2
        linarith
      have hcontra := incidence_telescoping_contradiction_proof t dT dimT dP dimP
        h_dimT0 h_dimP0 h_d0_mono h_step
      have hdT_last : dT (Fin.last (t + 1)) = R_last.d T := by
        simp [dT, R_last, F.projIter_last]
      have hdimT_last : dimT (Fin.last (t + 1)) = R_last.dim T := by
        simp [dimT, R_last, F.projIter_last]
      have hdP_last : dP (Fin.last (t + 1)) = R_last.d P_last := rfl
      have hdimP_last : dimP (Fin.last (t + 1)) = R_last.dim P_last := rfl
      rw [hdT_last, hdimT_last, hdP_last, hdimP_last] at hcontra
      simp only [SubvarSpace.eDefect] at hTe_le
      linarith
    -- Use the common section `(i, z)` to bound `G.sum S.deg ≤ O_R.sum R_last.deg`.
    rcases hcommon with ⟨i, z, hcov⟩
    have howner_ex : ∀ Z : S.Subvar, ∃ T : R_last.Subvar,
        Z ∈ G → T ∈ O_R ∧ Z ∈ F.fiberComps i T z := by
      intro Z
      by_cases hZG : Z ∈ G
      · rcases hcov Z hZG with ⟨T, hTO, hZT⟩
        exact ⟨T, fun _ => ⟨hTO, hZT⟩⟩
      · exact ⟨R_last.ambient, fun h => absurd h hZG⟩
    choose owner howner using howner_ex
    calc
      G.sum S.deg
          = O_R.sum (fun T => (G.filter (fun Z => owner Z = T)).sum S.deg) := by
            rw [Finset.sum_fiberwise_of_maps_to (fun Z hZ => (howner Z hZ).1)]
      _ ≤ O_R.sum (fun T => (F.fiberComps i T z).sum S.deg) := by
            refine Finset.sum_le_sum fun T _ => Finset.sum_le_sum_of_subset fun Z hZ => ?_
            rcases Finset.mem_filter.mp hZ with ⟨hZG, heq⟩
            rw [← heq]
            exact (howner Z hZG).2
      _ ≤ O_R.sum R_last.deg := Finset.sum_le_sum fun T _ => F.segre_fiber_deg_bound i T z

end GeometricHodgeZP
