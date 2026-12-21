-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.HodgeProjection
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace GeometricHodgeZP

section StrictHodgeProjection

/-- Rank-nullity decomposition of a Hodge-strict linear projection `p : G →ₗ[ℂ] G_ret`
modulo `F^0`:
`dim_ℂ (G / F^0 G) = dim_ℂ (p(G) / (F^0 G_ret ∩ p(G))) + dim_ℂ (mkQ (ker p))`. -/
private theorem strict_proj_finrank_eq
    {G G_ret : Type*} [AddCommGroup G] [Module ℂ G] [Module.Finite ℂ G]
    [AddCommGroup G_ret] [Module ℂ G_ret] [Module.Finite ℂ G_ret]
    (F0 : Submodule ℂ G) (F0_ret : Submodule ℂ G_ret)
    (p : G →ₗ[ℂ] G_ret)
    (hstrict : Submodule.map p F0 = F0_ret ⊓ LinearMap.range p) :
    Module.finrank ℂ (G ⧸ F0) =
      Module.finrank ℂ (LinearMap.range p ⧸ (F0_ret.comap (LinearMap.range p).subtype)) +
      Module.finrank ℂ (Submodule.map F0.mkQ (LinearMap.ker p)) := by
  let F0_im : Submodule ℂ (LinearMap.range p) := F0_ret.comap (LinearMap.range p).subtype
  let pbar : G →ₗ[ℂ] (LinearMap.range p ⧸ F0_im) := F0_im.mkQ.comp p.rangeRestrict
  have hF0_le : F0 ≤ LinearMap.ker pbar := by
    intro x hx
    rw [LinearMap.mem_ker]
    change F0_im.mkQ (p.rangeRestrict x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hpx : p x ∈ Submodule.map p F0 := ⟨x, hx, rfl⟩
    rw [hstrict] at hpx
    exact hpx.1
  let q : (G ⧸ F0) →ₗ[ℂ] (LinearMap.range p ⧸ F0_im) := F0.liftQ pbar hF0_le
  have hq_surj : Function.Surjective q := by
    intro y
    obtain ⟨⟨z, ⟨x, rfl⟩⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨F0.mkQ x, rfl⟩
  have hq_range : LinearMap.range q = ⊤ := LinearMap.range_eq_top.mpr hq_surj
  have hq_ker : LinearMap.ker q = Submodule.map F0.mkQ (LinearMap.ker p) := by
    ext u
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective F0 u
    change pbar x = 0 ↔ F0.mkQ x ∈ Submodule.map F0.mkQ (LinearMap.ker p)
    constructor
    · intro hx
      have hpx_F0ret : p x ∈ F0_ret := by
        have h0 : F0_im.mkQ (p.rangeRestrict x) = 0 := hx
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
        exact h0
      have hpx_mem : p x ∈ Submodule.map p F0 := by
        rw [hstrict]
        exact ⟨hpx_F0ret, ⟨x, rfl⟩⟩
      rcases hpx_mem with ⟨f, hf, hpf⟩
      refine ⟨x - f, ?_, ?_⟩
      · change p (x - f) = 0
        rw [map_sub, hpf, sub_self]
      · rw [map_sub]
        have hf0 : F0.mkQ f = 0 := (Submodule.Quotient.mk_eq_zero F0).mpr hf
        rw [hf0, sub_zero]
    · rintro ⟨k, hk, hkx⟩
      have hsub : x - k ∈ F0 := by
        rw [← Submodule.Quotient.mk_eq_zero F0]
        change F0.mkQ (x - k) = 0
        rw [map_sub, hkx, sub_self]
      have hpx : p x = p (x - k) := by
        rw [map_sub, LinearMap.mem_ker.mp hk, sub_zero]
      have hmem : p x ∈ F0_ret := by
        rw [hpx]
        have : p (x - k) ∈ Submodule.map p F0 := ⟨x - k, hsub, rfl⟩
        rw [hstrict] at this
        exact this.1
      change F0_im.mkQ (p.rangeRestrict x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hmem
  have hrn := LinearMap.finrank_range_add_finrank_ker q
  rw [hq_range, finrank_top, hq_ker] at hrn
  exact hrn.symm

/-- **Section 3.1 Equation (1)**: for any `HodgeStrictProjData dA dB dπA dπB`,
`0 ≤ d(A) - d(π A) ≤ d(B) - d(π B)` and `d(A) ≤ d(B)`. -/
theorem projection_increment_of_strict_hodge_proj_proof {dA dB dπA dπB : ℕ}
    (H : HodgeStrictProjData dA dB dπA dπB) :
    dπA ≤ dA ∧ dπB ≤ dB ∧ dA ≤ dB ∧
      (dA : ℤ) - (dπA : ℤ) ≤ (dB : ℤ) - (dπB : ℤ) := by
  let F0_A : Submodule ℂ H.g_A := H.F0_B.comap H.g_A.subtype
  let p_A : H.g_A →ₗ[ℂ] H.G_ret := H.p.comp H.g_A.subtype
  have hrange_A : LinearMap.range p_A = Submodule.map H.p H.g_A := by
    ext y
    simp [p_A]
  have hstrict_A' : Submodule.map p_A F0_A = H.F0_ret ⊓ LinearMap.range p_A := by
    rw [hrange_A, ← H.strict_A]
    ext y
    constructor
    · rintro ⟨⟨x, hxA⟩, hxF, rfl⟩
      exact ⟨x, ⟨hxA, hxF⟩, rfl⟩
    · rintro ⟨x, ⟨hxA, hxF⟩, rfl⟩
      exact ⟨⟨x, hxA⟩, hxF, rfl⟩
  have hdecB := strict_proj_finrank_eq H.F0_B H.F0_ret H.p H.strict_B
  have hdecA := strict_proj_finrank_eq F0_A H.F0_ret p_A hstrict_A'
  have him_finrank :
      Module.finrank ℂ (LinearMap.range p_A ⧸ (H.F0_ret.comap (LinearMap.range p_A).subtype)) =
        dπA := by
    have heq :
        Module.finrank ℂ (LinearMap.range p_A ⧸ (H.F0_ret.comap (LinearMap.range p_A).subtype)) =
          Module.finrank ℂ
            (Submodule.map H.p H.g_A ⧸ (H.F0_ret.comap (Submodule.map H.p H.g_A).subtype)) :=
      (Submodule.Quotient.equiv
        (H.F0_ret.comap (LinearMap.range p_A).subtype)
        (H.F0_ret.comap (Submodule.map H.p H.g_A).subtype)
        (LinearEquiv.ofEq _ _ hrange_A)
        (by
          ext ⟨y, hy⟩
          constructor
          · rintro ⟨⟨z, hz⟩, hzF, hzy⟩
            have hval : z = y := congrArg Subtype.val hzy
            simpa [hval] using hzF
          · intro hyF
            refine ⟨⟨y, hrange_A.symm ▸ hy⟩, hyF, ?_⟩
            apply Subtype.ext
            rfl)).finrank_eq
    exact heq.trans H.dπA_eq.symm
  have hF0_A_le : F0_A ≤ LinearMap.ker (H.F0_B.mkQ.comp H.g_A.subtype) := by
    intro x hx
    rw [LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero H.F0_B).mpr hx
  let emb : (H.g_A ⧸ F0_A) →ₗ[ℂ] (H.G_B ⧸ H.F0_B) :=
    F0_A.liftQ (H.F0_B.mkQ.comp H.g_A.subtype) hF0_A_le
  have hemb_inj : Function.Injective emb := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective F0_A u
    have h0 : H.F0_B.mkQ (H.g_A.subtype x) = 0 := hu
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact (Submodule.Quotient.mk_eq_zero F0_A).mpr h0
  have hdA_le_dB : dA ≤ dB := by
    have h1 : Module.finrank ℂ (H.g_A ⧸ F0_A) ≤ Module.finrank ℂ (H.G_B ⧸ H.F0_B) :=
      LinearMap.finrank_le_finrank_of_injective hemb_inj
    have hdA : dA = Module.finrank ℂ (H.g_A ⧸ F0_A) := H.dA_eq
    have hdB := H.dB_eq
    omega
  have hmap_le :
      Submodule.map emb (Submodule.map F0_A.mkQ (LinearMap.ker p_A)) ≤
        Submodule.map H.F0_B.mkQ (LinearMap.ker H.p) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(x : H.G_B), hx, rfl⟩
  have hker_le :
      Module.finrank ℂ (Submodule.map F0_A.mkQ (LinearMap.ker p_A)) ≤
        Module.finrank ℂ (Submodule.map H.F0_B.mkQ (LinearMap.ker H.p)) := by
    let S_A := Submodule.map F0_A.mkQ (LinearMap.ker p_A)
    have h1 :
        Module.finrank ℂ S_A =
          Module.finrank ℂ (Submodule.map emb S_A) :=
      ((LinearEquiv.ofInjective (emb.comp S_A.subtype)
          (hemb_inj.comp Subtype.val_injective)).trans
        (LinearEquiv.ofEq _ _ (by ext y; simp [LinearMap.mem_range, Submodule.mem_map]))).finrank_eq
    rw [h1]
    exact Submodule.finrank_mono hmap_le
  have hdB := H.dB_eq
  have hdπB := H.dπB_eq
  have hdA : dA = Module.finrank ℂ (H.g_A ⧸ F0_A) := H.dA_eq
  omega

/-! ### Explicit Graph Identification for `H ⊕ V` (Section 3.3, Proposition 3.2) -/

/-- Canonical filtered linear equivalence identifying `graphSubspace ρ / (F^0_H × F^0_V)`
with `G_H / F^0_H` (`d_{H⊕V}(W) = d_H(W)`). -/
noncomputable def graph_quotient_equiv
    {G_H G_V : Type*} [AddCommGroup G_H] [Module ℂ G_H]
    [AddCommGroup G_V] [Module ℂ G_V]
    (F0_H : Submodule ℂ G_H) (F0_V : Submodule ℂ G_V)
    (ρ : G_H →ₗ[ℂ] G_V)
    (hstrict : Submodule.map ρ F0_H = F0_V ⊓ LinearMap.range ρ) :
    (graphSubspace ρ ⧸ ((F0_H.prod F0_V).comap (graphSubspace ρ).subtype)) ≃ₗ[ℂ]
      (G_H ⧸ F0_H) := by
  let e : graphSubspace ρ ≃ₗ[ℂ] G_H :=
    { toFun := fun p => p.1.1
      invFun := fun x => ⟨(x, ρ x), ⟨x, rfl⟩⟩
      left_inv := fun ⟨⟨x, y⟩, ⟨x₀, hx₀⟩⟩ => by
        cases hx₀
        rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Submodule.Quotient.equiv _ _ e ?_
  ext x
  constructor
  · rintro ⟨⟨⟨x₀, y₀⟩, ⟨x₁, hx₁⟩⟩, hmem, rfl⟩
    cases hx₁
    exact hmem.1
  · intro hx
    refine ⟨⟨(x, ρ x), ⟨x, rfl⟩⟩, ?_, rfl⟩
    refine ⟨hx, ?_⟩
    have hρx : ρ x ∈ Submodule.map ρ F0_H := ⟨x, hx, rfl⟩
    rw [hstrict] at hρx
    exact hρx.1

/-- Canonical filtered linear equivalence identifying `graphSubspaceOn ρ S / (F^0_H × F^0_V)`
with `S / (S ∩ F^0_H)` (`d_{H⊕V}(Z) = d_H(Z)`). -/
noncomputable def graph_on_quotient_equiv
    {G_H G_V : Type*} [AddCommGroup G_H] [Module ℂ G_H]
    [AddCommGroup G_V] [Module ℂ G_V]
    (F0_H : Submodule ℂ G_H) (F0_V : Submodule ℂ G_V)
    (ρ : G_H →ₗ[ℂ] G_V) (S : Submodule ℂ G_H)
    (hstrict : Submodule.map ρ (S ⊓ F0_H) = F0_V ⊓ Submodule.map ρ S) :
    (graphSubspaceOn ρ S ⧸ ((F0_H.prod F0_V).comap (graphSubspaceOn ρ S).subtype)) ≃ₗ[ℂ]
      (S ⧸ (F0_H.comap S.subtype)) := by
  let e : graphSubspaceOn ρ S ≃ₗ[ℂ] S :=
    { toFun := fun p => ⟨p.1.1, by
        rcases p.2 with ⟨x, hxS, hxy⟩
        have hval : x = p.1.1 := congrArg Prod.fst hxy
        exact hval ▸ hxS⟩
      invFun := fun x => ⟨(x.1, ρ x.1), ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun ⟨⟨x, y⟩, ⟨x₀, hx₀, hxy⟩⟩ => by
        cases hxy
        rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Submodule.Quotient.equiv _ _ e ?_
  ext ⟨x, hxS⟩
  constructor
  · rintro ⟨⟨⟨x₀, y₀⟩, ⟨x₁, hx₁, hxy⟩⟩, hmem, hEq⟩
    cases hxy
    have hxval : x₁ = x := congrArg Subtype.val hEq
    subst hxval
    exact hmem.1
  · intro hxF
    refine ⟨⟨(x, ρ x), ⟨x, hxS, rfl⟩⟩, ?_, rfl⟩
    refine ⟨hxF, ?_⟩
    have hρx : ρ x ∈ Submodule.map ρ (S ⊓ F0_H) := ⟨x, ⟨hxS, hxF⟩, rfl⟩
    rw [hstrict] at hρx
    exact hρx.1

/-- **Section 3.3 (Proposition 3.2 graph subquotient drop monotonicity)**:
for `H : HodgeGraphSubquotientData dHZ dHW dVZ dVW`, explicitly proves both graph flag-orbit
dimension equalities `d_{H⊕V}(W) = d_H(W)` and `d_{H⊕V}(Z) = d_H(Z)`, together with
`0 ≤ d_H(Z) - d_V(Z) ≤ d_H(W) - d_V(W)`. -/
theorem graph_hodge_subquotient_drop_mono_proof {dHZ dHW dVZ dVW : ℕ}
    (H : HodgeGraphSubquotientData dHZ dHW dVZ dVW) :
    Module.finrank ℂ
      (graphSubspace H.ρ ⧸ ((H.F0_H.prod H.F0_V).comap (graphSubspace H.ρ).subtype)) = dHW ∧
    Module.finrank ℂ
      (graphSubspaceOn H.ρ H.g_H_Z ⧸
        ((H.F0_H.prod H.F0_V).comap (graphSubspaceOn H.ρ H.g_H_Z).subtype)) = dHZ ∧
    dVZ ≤ dHZ ∧ dVW ≤ dHW ∧
      (dHZ : ℤ) - (dVZ : ℤ) ≤ (dHW : ℤ) - (dVW : ℤ) := by
  have hgraph_W :
      Module.finrank ℂ
        (graphSubspace H.ρ ⧸ ((H.F0_H.prod H.F0_V).comap (graphSubspace H.ρ).subtype)) = dHW :=
    (graph_quotient_equiv H.F0_H H.F0_V H.ρ H.strict_W).finrank_eq.trans H.dHW_eq.symm
  have hgraph_Z :
      Module.finrank ℂ
        (graphSubspaceOn H.ρ H.g_H_Z ⧸
          ((H.F0_H.prod H.F0_V).comap (graphSubspaceOn H.ρ H.g_H_Z).subtype)) = dHZ :=
    (graph_on_quotient_equiv H.F0_H H.F0_V H.ρ H.g_H_Z H.strict_Z).finrank_eq.trans H.dHZ_eq.symm
  let P : HodgeStrictProjData dHZ dHW dVZ dVW :=
    { G_B := H.G_H
      F0_B := H.F0_H
      g_A := H.g_H_Z
      G_ret := H.G_V
      F0_ret := H.F0_V
      p := H.ρ
      strict_B := H.strict_W
      strict_A := H.strict_Z
      dB_eq := H.dHW_eq
      dA_eq := H.dHZ_eq
      dπB_eq := H.dVW_eq
      dπA_eq := H.dVZ_eq }
  have hres := projection_increment_of_strict_hodge_proj_proof P
  exact ⟨hgraph_W, hgraph_Z, hres.1, hres.2.1, hres.2.2.2⟩

end StrictHodgeProjection

end GeometricHodgeZP
