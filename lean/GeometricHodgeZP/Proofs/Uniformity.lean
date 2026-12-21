-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.GeometricInterfaces
import GeometricHodgeZP.Proofs.ArithmeticDescent
import GeometricHodgeZP.Proofs.HodgeProjection
import GeometricHodgeZP.Proofs.IncidenceCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

@[expose] public section

namespace GeometricHodgeZP

open scoped BigOperators

theorem subquotient_e_optimal_subset_proof (S_V S_H : SubvarSpace)
    (toH : S_V.Subvar → S_H.Subvar) (fromH : S_H.Subvar → S_V.Subvar)
    (h_to_from : ∀ W, toH (fromH W) = W)
    (h_le : ∀ {Z W}, S_V.le Z W ↔ S_H.le (toH Z) (toH W))
    (h_rc : ∀ {Z X}, S_V.relClosedIn Z X ↔ S_H.relClosedIn (toH Z) (toH X))
    (h_dim : ∀ Z, S_H.dim (toH Z) = S_V.dim Z)
    (h_drop : ∀ {Z W}, S_V.le Z W →
      (S_H.d (toH Z) : ℤ) - (S_V.d Z : ℤ) ≤ (S_H.d (toH W) : ℤ) - (S_V.d W : ℤ))
    (X Z : S_V.Subvar) (hZ : S_V.IsEOptimal X Z) :
    S_H.IsEOptimal (toH X) (toH Z) := by
  refine ⟨(h_rc).mp hZ.1, ?_⟩
  intro W hWX hle hne
  let W₀ := fromH W
  have hW_eq : toH W₀ = W := h_to_from W
  have hW₀X : S_V.relClosedIn W₀ X := (h_rc).mpr (by simpa [SubvarSpace.asInput, hW_eq] using hWX)
  have hZW₀ : S_V.le Z W₀ := (h_le).mpr (by simpa [hW_eq] using hle)
  have hZW₀_ne : Z ≠ W₀ := by
    intro heq
    apply hne
    rw [heq, hW_eq]
  have hlt : S_V.eDefect Z < S_V.eDefect W₀ := hZ.2 W₀ hW₀X hZW₀ hZW₀_ne
  have hdrop := h_drop hZW₀
  have hdimZ := h_dim Z
  have hdimW₀ := h_dim W₀
  rw [← hW_eq]
  dsimp only [SubvarSpace.eDefect] at hlt ⊢
  linarith

/-- Helper: if `O_e(X)` is finite on a general locally closed input `X`, then `Σ(X)` is
bounded by a finite natural number. -/
theorem sigmaEIn_le_of_finite (S : SubvarSpace) (X : LocalClosedInput S)
    (hfin : (S.eOptimaIn X).Finite) :
    ∃ N : ℕ, S.sigmaEIn X ≤ (N : ENat) := by
  classical
  refine ⟨hfin.toFinset.sum S.deg, ?_⟩
  unfold SubvarSpace.sigmaEIn
  refine iSup₂_le fun F hF => ?_
  have hsub : F ⊆ hfin.toFinset := by
    intro Z hZ
    exact hfin.mem_toFinset.mpr (hF Z hZ)
  exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- Helper: if `Σ(X) ≤ N` for a natural number `N`, then `O_e(X)` is finite. -/
theorem finite_of_sigmaEIn_le_nat (S : SubvarSpace) (X : LocalClosedInput S) {N : ℕ}
    (hbound : S.sigmaEIn X ≤ (N : ENat)) :
    (S.eOptimaIn X).Finite := by
  by_contra hInf
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hInf (N + 1)
  have hFopt : ∀ Z ∈ F, S.IsEOptimalIn X Z := fun Z hZ => hFsub hZ
  have hle : ((F.sum S.deg : ℕ) : ENat) ≤ (N : ENat) :=
    le_trans (le_iSup₂_of_le F hFopt le_rfl) hbound
  have hsum_le : F.sum S.deg ≤ N := by exact_mod_cast hle
  have hcard_le : F.card ≤ F.sum S.deg := by
    calc F.card = F.sum (fun _ => 1) := by simp
      _ ≤ F.sum S.deg := Finset.sum_le_sum fun Z _ => S.deg_pos Z
  omega

theorem uniform_e_optima_degree_bound_proof {S_V : SubvarSpace}
    (U : UniformGeometricSystem S_V) :
    ∃ C : ℕ → ℕ, ∀ X : S_V.Subvar, S_V.sigmaE X ≤ (C (S_V.deg X) : ENat) := by
  classical
  have hArithFin : ∀ D : ℕ, ∃ N : ℕ,
      (U.univR D (Fin.last (U.univT D + 1))).sigmaEIn (U.univInput D) ≤ (N : ENat) := by
    intro D
    have hfin := (arithmetic_optima_finite_and_descent_proof (U.univArith D)).1
    exact sigmaEIn_le_of_finite _ _ hfin
  choose C hC using hArithFin
  refine ⟨C, fun X => ?_⟩
  let D := S_V.deg X
  -- Step 1: Subquotient dominance `Σ_V(X) ≤ Σ_H(toH X)`, with `d_H - d_V` monotonicity
  -- PROVED via `graph_hodge_subquotient_drop_mono_proof`.
  have hDropMono : ∀ {Z W : S_V.Subvar}, S_V.le Z W →
      (U.S_H.d (U.toH Z) : ℤ) - (S_V.d Z : ℤ) ≤
        (U.S_H.d (U.toH W) : ℤ) - (S_V.d W : ℤ) := by
    intro Z W hZW
    obtain ⟨hGraph⟩ := U.subquotient_hodge_graph hZW
    exact (graph_hodge_subquotient_drop_mono_proof hGraph).2.2.2.2
  have hVH : S_V.sigmaE X ≤ U.S_H.sigmaE (U.toH X) := by
    unfold SubvarSpace.sigmaE SubvarSpace.sigmaEIn
    refine iSup₂_le fun F hF => ?_
    have hinj : Function.Injective U.toH := by
      intro a b hab
      have := congrArg U.fromH hab
      simpa [U.fromH_toH] using this
    let F' := F.image U.toH
    have hF'opt : ∀ W ∈ F', U.S_H.IsEOptimal (U.toH X) W := by
      intro W hW
      rcases Finset.mem_image.mp hW with ⟨Z, hZ, rfl⟩
      exact subquotient_e_optimal_subset_proof S_V U.S_H U.toH U.fromH U.toH_fromH
        U.toH_le U.toH_relClosed U.toH_dim hDropMono X Z (hF Z hZ)
    have hsum : F.sum S_V.deg = F'.sum U.S_H.deg := by
      rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
      refine Finset.sum_congr rfl fun Z _ => (U.toH_deg Z).symm
    rw [hsum]
    exact le_iSup₂_of_le F' hF'opt le_rfl
  -- Step 2: Spreading `Σ_H(toH X) ≤ Σ_arith(spread (toH X))`
  have hSpread : U.S_H.sigmaE (U.toH X) ≤ U.S_arith.sigmaE (U.spread (U.toH X)) := by
    unfold SubvarSpace.sigmaE SubvarSpace.sigmaEIn
    refine iSup₂_le fun F hF => ?_
    let F' := F.image U.spread
    have hF'opt : ∀ W ∈ F', U.S_arith.IsEOptimal (U.spread (U.toH X)) W := by
      intro W hW
      rcases Finset.mem_image.mp hW with ⟨Z, hZ, rfl⟩
      have hZopt := hF Z hZ
      have hZrc : U.S_arith.relClosedIn (U.spread Z) (U.spread (U.toH X)) :=
        U.spread_relClosed hZopt.1
      refine ⟨hZrc, ?_⟩
      intro W' hW'rc hle' hne'
      obtain ⟨W₀, hW₀rc, hW₀eq⟩ := U.spread_unlift hW'rc
      have hZW'_rc : U.S_arith.relClosedIn (U.spread Z) (U.spread W₀) := by
        have h1 : U.S_arith.relClosedIn (U.spread Z) W' :=
          U.S_arith.relClosedIn_of_le hZrc hle' (U.S_arith.relClosedIn_le hW'rc)
        rwa [← hW₀eq] at h1
      obtain ⟨Z₀, hZ₀rc, hZ₀eq⟩ := U.spread_unlift hZW'_rc
      have hZ₀_eq_Z : Z₀ = Z := U.spread_inj hZ₀eq
      have hZW₀ : U.S_H.le Z W₀ := by
        rw [← hZ₀_eq_Z]
        exact U.S_H.relClosedIn_le hZ₀rc
      have hZW₀_ne : Z ≠ W₀ := by
        intro heq
        apply hne'
        rw [heq, hW₀eq]
      have hlt := hZopt.2 W₀ hW₀rc hZW₀ hZW₀_ne
      rw [← hW₀eq]
      dsimp only [SubvarSpace.eDefect] at hlt ⊢
      rw [U.spread_d Z, U.spread_dim Z, U.spread_d W₀, U.spread_dim W₀]
      exact hlt
    have hsum : F.sum U.S_H.deg = F'.sum U.S_arith.deg := by
      rw [Finset.sum_image (fun a _ b _ hab => U.spread_inj hab)]
      refine Finset.sum_congr rfl fun Z _ => (U.spread_deg Z).symm
    rw [hsum]
    exact le_iSup₂_of_le F' hF'opt le_rfl
  -- Step 3: Universal degree-D incidence family (single fixed `univInput D` for all `U` of deg ≤ D)
  have hdeg : U.S_arith.deg (U.spread (U.toH X)) ≤ D := by
    rw [U.spread_deg, U.toH_deg]
  obtain ⟨fam, ⟨hOpen⟩⟩ := U.univ_fiber_cover D (U.spread (U.toH X)) hdeg
  have hOpenLe : U.S_arith.sigmaE (U.spread (U.toH X)) ≤ U.S_arith.sigmaEIn fam.Yb :=
    (open_restriction_e_optimal_and_sigma_le_proof U.S_arith _ fam.Yb hOpen).2
  have hInc : U.S_arith.sigmaEIn fam.Yb ≤
      (U.univR D (Fin.last (U.univT D + 1))).sigmaEIn (U.univInput D) :=
    common_section_fiber_bound_proof fam
  exact le_trans hVH (le_trans hSpread (le_trans hOpenLe (le_trans hInc (hC D))))

end GeometricHodgeZP
