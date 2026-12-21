-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace GeometricHodgeZP

open scoped BigOperators

/-- Local chart model of a horizontal `C^1` real ray arc `γ(t) = (u(t), v(t))` in the
smooth codimension-`a` manifold `N` (Section 4.5, Lemma 4.5), where the local subdomain
`D_Z ∩ N` is cut out by `v = 0` and the holomorphic horizontal subbundle `E = TN ∩ H`
(of complex rank `h(Z)`, hence real rank `r = 2 h(Z)` over `ℝ`) has real frame transverse
components `frame j (u, v)` vanishing along `D_Z` (`frame j u 0 = 0`) and satisfying a
local Lipschitz estimate against `0` along the path `(u(t), v(t))` for `t ∈ [0, T]` (requiring
no global Lipschitz extension outside the small chart containing the compact path).

Mathlib's Grönwall ODE inequality proves unconditionally that every such arc with `v 0 = 0`
satisfies `v t = 0` for all `t ∈ [0, T]`. -/
structure HorizontalArcChartData where
  /-- Transverse real normed space `E_v` cutting out `D_Z ∩ N = {v = 0}`. -/
  E_v : Type
  [EvNorm : NormedAddCommGroup E_v]
  [EvSpace : NormedSpace ℝ E_v]
  /-- Tangential coordinate space `E_u` along `D_Z ∩ N`. -/
  E_u : Type
  /-- Real frame rank `r` of `E = TN ∩ H` (generally `2 h(Z)` over `ℝ`). -/
  r : ℕ
  /-- Right endpoint `T ≥ 0` of the real parameter interval `[0, T]`. -/
  T : ℝ
  hT : 0 ≤ T
  /-- Tangential and transverse coordinates `u(t), v(t)` of the horizontal arc. -/
  u : ℝ → E_u
  v : ℝ → E_v
  /-- Continuous real frame coefficients `c_j(t)` expressing `γ'(t) = ∑ c_j(t) e_j(γ(t))`. -/
  c : Fin r → ℝ → ℝ
  c_cont : ∀ j : Fin r, ContinuousOn (c j) (Set.Icc 0 T)
  /-- Transverse component `e_j^v(u, v)` of the local real frame of `E = TN ∩ H`. -/
  frame : Fin r → E_u → E_v → E_v
  /-- Tangency of `E = TN ∩ H` to `D_Z` along `D_Z = {v = 0}`. -/
  frame_tangent : ∀ (j : Fin r) (x : E_u), frame j x 0 = 0
  /-- Local Lipschitz bound along the compact arc path `t ∈ [0, T]` against `v = 0`
  (from holomorphy/smoothness of the frame on a small chart containing `(u(t), v(t))`). -/
  L : NNReal
  frame_lip_along_path : ∀ (j : Fin r) (t : ℝ), t ∈ Set.Icc 0 T →
    ‖frame j (u t) (v t) - frame j (u t) 0‖ ≤ (L : ℝ) * ‖v t - 0‖
  /-- The arc starts on `D_Z` (`v(0) = 0`). -/
  v_zero : v 0 = 0
  /-- Continuity of `v` on `[0, T]` and differential equation `v'(t) = ∑ c_j(t) e_j^v(u(t), v(t))`. -/
  v_cont : ContinuousOn v (Set.Icc 0 T)
  v_deriv : ∀ t ∈ Set.Ico 0 T,
    HasDerivWithinAt v (∑ j : Fin r, c j t • frame j (u t) (v t)) (Set.Ici t) t

attribute [instance]
  HorizontalArcChartData.EvNorm HorizontalArcChartData.EvSpace

end GeometricHodgeZP
