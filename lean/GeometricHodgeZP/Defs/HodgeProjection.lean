-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

namespace GeometricHodgeZP

/-- The graph subspace `{(x, ρ x) | x ∈ G_H} ⊆ G_H × G_V` of a linear map
`ρ : G_H →ₗ[ℂ] G_V`, representing the joint generic Mumford--Tate Lie algebra of `H ⊕ V`
on `W` (Section 3.3, proof of Proposition 3.2). -/
def graphSubspace {G_H G_V : Type*} [AddCommGroup G_H] [Module ℂ G_H]
    [AddCommGroup G_V] [Module ℂ G_V] (ρ : G_H →ₗ[ℂ] G_V) :
    Submodule ℂ (G_H × G_V) :=
  LinearMap.range (LinearMap.id.prod ρ)

/-- The restricted graph subspace `{(x, ρ x) | x ∈ S} ⊆ G_H × G_V` on a subspace
`S ≤ G_H`, representing the joint generic Mumford--Tate Lie algebra of `H ⊕ V` on a
specialization `Z ⊆ W` (Section 3.3, proof of Proposition 3.2). -/
def graphSubspaceOn {G_H G_V : Type*} [AddCommGroup G_H] [Module ℂ G_H]
    [AddCommGroup G_V] [Module ℂ G_V] (ρ : G_H →ₗ[ℂ] G_V) (S : Submodule ℂ G_H) :
    Submodule ℂ (G_H × G_V) :=
  Submodule.map (LinearMap.id.prod ρ) S

/-- Strict projection data for complexified generic Mumford--Tate Lie algebras along a
specialization `A ⊆ B` under a coordinate or summand projection `π` (Section 3.1,
Equation (1)).

External mathematical inputs recorded explicitly as fields:
- OpenAI (December 11, 2026 preprint, Lemma 6.2): the flag-orbit dimension `d` equals
  `dim_ℂ (g / F^0 g)` for the complexified generic Mumford--Tate Lie algebra `g`.
- Deligne (1971, strictness of morphisms of pure Hodge structures): the projection
  `p : g_B → g_{π B}` is strictly compatible with the Hodge filtration `F^0` on both `g_B`
  and `g_A ⊆ g_B`. -/
structure HodgeStrictProjData (dA dB dπA dπB : ℕ) where
  G_B : Type
  [GBAdd : AddCommGroup G_B]
  [GBMod : Module ℂ G_B]
  [GBFin : Module.Finite ℂ G_B]
  F0_B : Submodule ℂ G_B
  g_A : Submodule ℂ G_B
  G_ret : Type
  [GretAdd : AddCommGroup G_ret]
  [GretMod : Module ℂ G_ret]
  [GretFin : Module.Finite ℂ G_ret]
  F0_ret : Submodule ℂ G_ret
  p : G_B →ₗ[ℂ] G_ret
  strict_B : Submodule.map p F0_B = F0_ret ⊓ LinearMap.range p
  strict_A : Submodule.map p (g_A ⊓ F0_B) = F0_ret ⊓ Submodule.map p g_A
  dB_eq : dB = Module.finrank ℂ (G_B ⧸ F0_B)
  dA_eq : dA = Module.finrank ℂ (g_A ⧸ (F0_B.comap g_A.subtype))
  dπB_eq : dπB =
    Module.finrank ℂ (LinearMap.range p ⧸ (F0_ret.comap (LinearMap.range p).subtype))
  dπA_eq : dπA =
    Module.finrank ℂ (Submodule.map p g_A ⧸ (F0_ret.comap (Submodule.map p g_A).subtype))

attribute [instance]
  HodgeStrictProjData.GBAdd HodgeStrictProjData.GBMod HodgeStrictProjData.GBFin
  HodgeStrictProjData.GretAdd HodgeStrictProjData.GretMod HodgeStrictProjData.GretFin

/-- Graph-representation data for passing from an ambient direct-sum cohomology variation `H`
to a geometric tensor-construction subquotient `V` along a specialization `Z ⊆ W`
(Section 3.3, proof of Proposition 3.2).

At the Lie-algebra level, tensor functoriality identifies the joint generic Mumford--Tate
Lie algebra for `H ⊕ V` on `W` (resp. `Z`) with `graphSubspace ρ` (resp.
`graphSubspaceOn ρ g_H_Z`) inside `G_H × G_V`, endowed with the product Hodge filtration
`F0_H × F0_V`. `graph_hodge_subquotient_drop_mono` proves explicitly in Lean both graph
flag-orbit dimension equalities `d_{H⊕V}(W) = d_H(W)` and `d_{H⊕V}(Z) = d_H(Z)` together
with `0 ≤ d_H(Z) - d_V(Z) ≤ d_H(W) - d_V(W)`. -/
structure HodgeGraphSubquotientData (dHZ dHW dVZ dVW : ℕ) where
  G_H : Type
  [GHAdd : AddCommGroup G_H]
  [GHMod : Module ℂ G_H]
  [GHFin : Module.Finite ℂ G_H]
  F0_H : Submodule ℂ G_H
  g_H_Z : Submodule ℂ G_H
  G_V : Type
  [GVAdd : AddCommGroup G_V]
  [GVMod : Module ℂ G_V]
  [GVFin : Module.Finite ℂ G_V]
  F0_V : Submodule ℂ G_V
  ρ : G_H →ₗ[ℂ] G_V
  strict_W : Submodule.map ρ F0_H = F0_V ⊓ LinearMap.range ρ
  strict_Z : Submodule.map ρ (g_H_Z ⊓ F0_H) = F0_V ⊓ Submodule.map ρ g_H_Z
  dHW_eq : dHW = Module.finrank ℂ (G_H ⧸ F0_H)
  dHZ_eq : dHZ = Module.finrank ℂ (g_H_Z ⧸ (F0_H.comap g_H_Z.subtype))
  dVW_eq : dVW =
    Module.finrank ℂ (LinearMap.range ρ ⧸ (F0_V.comap (LinearMap.range ρ).subtype))
  dVZ_eq : dVZ =
    Module.finrank ℂ (Submodule.map ρ g_H_Z ⧸ (F0_V.comap (Submodule.map ρ g_H_Z).subtype))

attribute [instance]
  HodgeGraphSubquotientData.GHAdd HodgeGraphSubquotientData.GHMod HodgeGraphSubquotientData.GHFin
  HodgeGraphSubquotientData.GVAdd HodgeGraphSubquotientData.GVMod HodgeGraphSubquotientData.GVFin

end GeometricHodgeZP
