-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.HorizontalODE
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace GeometricHodgeZP

open scoped BigOperators

/-- **Section 4.5 (Lemma 4.5 Grönwall horizontal ODE uniqueness — unconditional in Mathlib)**:
Every `C^1` horizontal arc `γ(t) = (u(t), v(t))` in a local chart with `v(0) = 0` whose
velocity lies in a Lipschitz frame tangent to `{v = 0}` stays in `{v = 0}` on `[0, T]`.
Proved via Mathlib's `eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`
(Grönwall's inequality). -/
theorem horizontal_arc_stays_in_subdomain_proof (A : HorizontalArcChartData) :
    ∀ t ∈ Set.Icc 0 A.T, A.v t = 0 := by
  have hM_ex : ∀ j : Fin A.r, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 A.T, ‖A.c j t‖ ≤ M := by
    intro j
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (A.c_cont j)
    exact ⟨max M 0, le_max_right _ _, fun t ht => le_trans (hM t ht) (le_max_left _ _)⟩
  choose M hM_nonneg hM_bound using hM_ex
  let K : ℝ := (∑ j : Fin A.r, M j) * (A.L : ℝ)
  have hbound : ∀ t ∈ Set.Ico 0 A.T,
      ‖∑ j : Fin A.r, A.c j t • A.frame j (A.u t) (A.v t)‖ ≤ K * ‖A.v t‖ := by
    intro t ht
    have ht_icc : t ∈ Set.Icc 0 A.T := ⟨ht.1, le_of_lt ht.2⟩
    calc
      ‖∑ j : Fin A.r, A.c j t • A.frame j (A.u t) (A.v t)‖
          ≤ ∑ j : Fin A.r, ‖A.c j t • A.frame j (A.u t) (A.v t)‖ := norm_sum_le _ _
      _ = ∑ j : Fin A.r, ‖A.c j t‖ * ‖A.frame j (A.u t) (A.v t)‖ := by
            refine Finset.sum_congr rfl fun j _ => norm_smul _ _
      _ ≤ ∑ j : Fin A.r, M j * ((A.L : ℝ) * ‖A.v t‖) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have he_norm : ‖A.frame j (A.u t) (A.v t)‖ ≤ (A.L : ℝ) * ‖A.v t‖ := by
              have h := A.frame_lip_along_path j t ht_icc
              rwa [A.frame_tangent j (A.u t), sub_zero, sub_zero] at h
            exact mul_le_mul (hM_bound j t ht_icc) he_norm (norm_nonneg _) (hM_nonneg j)
      _ = K * ‖A.v t‖ := by
            simp only [K, ← Finset.sum_mul, mul_assoc]
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right A.v_cont A.v_deriv A.v_zero hbound

end GeometricHodgeZP
