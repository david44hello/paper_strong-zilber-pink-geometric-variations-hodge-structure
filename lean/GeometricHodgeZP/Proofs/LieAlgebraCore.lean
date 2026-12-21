-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.LieAlgebraCore
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace GeometricHodgeZP

open scoped BigOperators TensorProduct

/-! ### Section 4.1 Monodromy Counterexample -/

theorem p1_times_p1_swap_monodromy_proof :
    p1Swap.comp p1Swap = LinearMap.id ∧
    p1Swap (1, 1) = (1, 1) ∧
    (∀ u v : ℤ × ℤ, (p1Swap u).1 * (p1Swap v).2 + (p1Swap u).2 * (p1Swap v).1 =
      u.1 * v.2 + u.2 * v.1) ∧
    p1Swap ≠ LinearMap.id := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · apply LinearMap.ext
    intro ⟨a, b⟩
    rfl
  · intro ⟨a, b⟩ ⟨c, d⟩
    change b * c + a * d = a * d + b * c
    ring
  · intro h
    have h10 := congrArg (fun f : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) => f (1, 0)) h
    simp [p1Swap] at h10

/-! ### Section 4.5 Direct Real-Simple Killing-Orthogonal Proof of BKU Proposition 7.5 -/

section RealGradedSimpleLie

variable {L_R : Type*} [LieRing L_R] [LieAlgebra ℝ L_R]

private lemma complexConj_tmul (z : ℂ) (x : L_R) :
    complexConj (z ⊗ₜ[ℝ] x) = (starRingEnd ℂ z) ⊗ₜ[ℝ] x := rfl

lemma complexConj_involutive (w : ℂ ⊗[ℝ] L_R) :
    complexConj (complexConj w) = w := by
  induction w using TensorProduct.inductionOn with
  | tmul z x =>
    simp [complexConj_tmul]
  | add w₁ w₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂]

private lemma complexConj_smul (c : ℂ) (w : ℂ ⊗[ℝ] L_R) :
    complexConj (c • w) = (starRingEnd ℂ c) • complexConj w := by
  induction w using TensorProduct.inductionOn with
  | tmul z x =>
    simp [TensorProduct.smul_tmul', smul_eq_mul, complexConj_tmul]
  | add w₁ w₂ ih₁ ih₂ =>
    rw [smul_add, map_add, ih₁, ih₂, map_add, smul_add]

private lemma lie_addC (x y z : ℂ ⊗[ℝ] L_R) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  rw [← lie_skew, add_lie, ← lie_skew x y, ← lie_skew x z, neg_add]

private lemma lie_zeroC (x : ℂ ⊗[ℝ] L_R) : ⁅x, (0 : ℂ ⊗[ℝ] L_R)⁆ = 0 := by
  rw [← lie_skew, zero_lie, neg_zero]

private lemma smul_lieC (c : ℂ) (x y : ℂ ⊗[ℝ] L_R) : ⁅c • x, y⁆ = c • ⁅x, y⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul z₁ a₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul z₂ a₂ =>
      simp [TensorProduct.smul_tmul', smul_eq_mul, LieAlgebra.ExtendScalars.bracket_tmul, mul_assoc]
    | add y₁ y₂ ih₁ ih₂ =>
      rw [lie_addC, lie_addC, smul_add, ih₁, ih₂]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [smul_add, add_lie, add_lie, smul_add, ih₁, ih₂]

private lemma lie_smulC (c : ℂ) (x y : ℂ ⊗[ℝ] L_R) : ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
  rw [← lie_skew, smul_lieC, ← lie_skew x y, smul_neg]

private lemma complexConj_lie (u v : ℂ ⊗[ℝ] L_R) :
    complexConj ⁅u, v⁆ = ⁅complexConj u, complexConj v⁆ := by
  induction u using TensorProduct.inductionOn with
  | tmul z₁ x₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul z₂ x₂ =>
      simp [LieAlgebra.ExtendScalars.bracket_tmul, complexConj_tmul]
    | add v₁ v₂ ih₁ ih₂ =>
      rw [lie_addC, map_add, ih₁, ih₂, map_add, lie_addC]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [add_lie, map_add, ih₁, ih₂, map_add, add_lie]

private lemma one_tmul_injective : Function.Injective (fun v : L_R => (1 : ℂ) ⊗ₜ[ℝ] v) := by
  let reExtract : (ℂ ⊗[ℝ] L_R) →ₗ[ℝ] L_R :=
    (TensorProduct.lid ℝ L_R).toLinearMap.comp (LinearMap.rTensor L_R Complex.reLm)
  intro u v h
  have hre := congrArg reExtract h
  simpa [reExtract] using hre

private lemma exists_real_of_add_conj (w : ℂ ⊗[ℝ] L_R) :
    ∃ u : L_R, w + complexConj w = (1 : ℂ) ⊗ₜ[ℝ] u := by
  induction w using TensorProduct.inductionOn with
  | tmul z x =>
    refine ⟨(2 * z.re) • x, ?_⟩
    rw [complexConj_tmul, ← TensorProduct.add_tmul, Complex.add_conj z]
    have hsmul : ((2 * z.re : ℝ) : ℂ) = (2 * z.re : ℝ) • (1 : ℂ) := by
      rw [Complex.real_smul, mul_one]
    rw [hsmul, TensorProduct.smul_tmul]
  | add w₁ w₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨u₁, hu₁⟩
    rcases ih₂ with ⟨u₂, hu₂⟩
    refine ⟨u₁ + u₂, ?_⟩
    rw [map_add, TensorProduct.tmul_add, ← hu₁, ← hu₂]
    abel

private lemma exists_real_of_sub_conj (w : ℂ ⊗[ℝ] L_R) :
    ∃ v : L_R, (-Complex.I) • (w - complexConj w) = (1 : ℂ) ⊗ₜ[ℝ] v := by
  induction w using TensorProduct.inductionOn with
  | tmul z x =>
    refine ⟨(2 * z.im) • x, ?_⟩
    rw [complexConj_tmul, ← TensorProduct.sub_tmul, TensorProduct.smul_tmul', smul_eq_mul]
    have him : -Complex.I * (z - (starRingEnd ℂ) z) = ((2 * z.im : ℝ) : ℂ) := by
      rw [Complex.sub_conj z]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        -Complex.I * (((2 * z.im : ℝ) : ℂ) * Complex.I)
            = -((2 * z.im : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
        _ = -((2 * z.im : ℝ) : ℂ) * (-1) := by rw [hI2]
        _ = ((2 * z.im : ℝ) : ℂ) := by ring
    rw [him]
    have hsmul : ((2 * z.im : ℝ) : ℂ) = (2 * z.im : ℝ) • (1 : ℂ) := by
      rw [Complex.real_smul, mul_one]
    rw [hsmul, TensorProduct.smul_tmul]
  | add w₁ w₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨v₁, hv₁⟩
    rcases ih₂ with ⟨v₂, hv₂⟩
    refine ⟨v₁ + v₂, ?_⟩
    rw [TensorProduct.tmul_add, ← hv₁, ← hv₂, map_add]
    have hlin : (w₁ + w₂) - (complexConj w₁ + complexConj w₂) =
        (w₁ - complexConj w₁) + (w₂ - complexConj w₂) := by abel
    rw [hlin, smul_add]

private lemma eq_zero_of_add_sub_conj_zero {w : ℂ ⊗[ℝ] L_R}
    (hadd : w + complexConj w = 0)
    (hsub : (-Complex.I) • (w - complexConj w) = 0) :
    w = 0 := by
  have hsub0 : w - complexConj w = 0 := by
    have hI : Complex.I • ((-Complex.I) • (w - complexConj w)) = 0 := by rw [hsub, smul_zero]
    rw [smul_smul] at hI
    have hmul : Complex.I * -Complex.I = (1 : ℂ) := by
      rw [mul_neg, Complex.I_mul_I, neg_neg]
    rwa [hmul, one_smul] at hI
  have h2 : (2 : ℂ) • w = 0 := by
    have : w + w = (w + complexConj w) + (w - complexConj w) := by abel
    rw [hadd, hsub0, add_zero] at this
    simpa [two_smul] using this
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp h2).resolve_left h2ne

private lemma real_eq_zero_of_forall_lie_eq_zero_of_isSimple
    [LieAlgebra.IsSimple ℝ L_R] {u : L_R} (hu : ∀ y : L_R, ⁅u, y⁆ = 0) :
    u = 0 := by
  have hcenter : LieAlgebra.center ℝ L_R = ⊥ := by
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℝ) (L := L_R) (LieAlgebra.center ℝ L_R) with
      hbot | htop
    · exact hbot
    · exfalso
      apply LieAlgebra.IsSimple.non_abelian (R := ℝ) (L := L_R)
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ LieAlgebra.center ℝ L_R := by rw [htop]; trivial
      have := (LieModule.mem_maxTrivSubmodule ℝ L_R L_R a).mp ha b
      rw [← lie_skew, this, neg_zero]
  have humem : u ∈ LieAlgebra.center ℝ L_R := by
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
    intro y
    rw [← lie_skew, hu y, neg_zero]
  rw [hcenter] at humem
  exact humem

private lemma eq_zero_of_forall_lie_eq_zero_complex
    [LieAlgebra.IsSimple ℝ L_R] {x : ℂ ⊗[ℝ] L_R} (hx : ∀ y : ℂ ⊗[ℝ] L_R, ⁅x, y⁆ = 0) :
    x = 0 := by
  have hconj_x : ∀ y : ℂ ⊗[ℝ] L_R, ⁅complexConj x, y⁆ = 0 := by
    intro y
    have h1 := congrArg complexConj (hx (complexConj y))
    rw [complexConj_lie, complexConj_involutive, map_zero] at h1
    exact h1
  rcases exists_real_of_add_conj x with ⟨u, hu⟩
  rcases exists_real_of_sub_conj x with ⟨v, hv⟩
  have hu0 : u = 0 := by
    apply real_eq_zero_of_forall_lie_eq_zero_of_isSimple
    intro y
    apply one_tmul_injective
    dsimp only
    have hbr : (1 : ℂ) ⊗ₜ[ℝ] ⁅u, y⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] u, (1 : ℂ) ⊗ₜ[ℝ] y⁆ := by
      simp [LieAlgebra.ExtendScalars.bracket_tmul]
    rw [hbr, ← hu, add_lie, hx, hconj_x, add_zero, TensorProduct.tmul_zero]
  have hv0 : v = 0 := by
    apply real_eq_zero_of_forall_lie_eq_zero_of_isSimple
    intro y
    apply one_tmul_injective
    dsimp only
    have hbr : (1 : ℂ) ⊗ₜ[ℝ] ⁅v, y⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] v, (1 : ℂ) ⊗ₜ[ℝ] y⁆ := by
      simp [LieAlgebra.ExtendScalars.bracket_tmul]
    rw [hbr, ← hv, smul_lieC, sub_lie, hx, hconj_x, sub_zero, smul_zero, TensorProduct.tmul_zero]
  rw [hu0, TensorProduct.tmul_zero] at hu
  rw [hv0, TensorProduct.tmul_zero] at hv
  exact eq_zero_of_add_sub_conj_zero hu hv

private lemma real_ideal_dichotomy_of_conj_inv
    [LieAlgebra.IsSimple ℝ L_R]
    (I : LieIdeal ℂ (ℂ ⊗[ℝ] L_R))
    (hconj : ∀ w ∈ I, complexConj w ∈ I) :
    I = ⊥ ∨ I = ⊤ := by
  let I_R : LieIdeal ℝ L_R :=
    { carrier := { u : L_R | (1 : ℂ) ⊗ₜ[ℝ] u ∈ I }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change (1 : ℂ) ⊗ₜ[ℝ] (a + b) ∈ I
        rw [TensorProduct.tmul_add]
        exact I.add_mem ha hb
      smul_mem' := fun r {a} ha => by
        change (1 : ℂ) ⊗ₜ[ℝ] (r • a) ∈ I
        rw [← TensorProduct.smul_tmul]
        have hr : r • (1 : ℂ) = (r : ℂ) := by rw [Complex.real_smul, mul_one]
        rw [hr]
        have hsm := I.smul_mem (r : ℂ) ha
        rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hsm
      lie_mem := fun {y u} hu => by
        change (1 : ℂ) ⊗ₜ[ℝ] ⁅y, u⁆ ∈ I
        have hbr : (1 : ℂ) ⊗ₜ[ℝ] ⁅y, u⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] y, (1 : ℂ) ⊗ₜ[ℝ] u⁆ := by
          simp [LieAlgebra.ExtendScalars.bracket_tmul]
        rw [hbr]
        exact I.lie_mem hu }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℝ) (L := L_R) I_R with hbot | htop
  · left
    ext w
    refine ⟨fun hw => ?_, fun hw => by have : w = 0 := hw; rw [this]; exact I.zero_mem⟩
    rcases exists_real_of_add_conj w with ⟨u, hu⟩
    rcases exists_real_of_sub_conj w with ⟨v, hv⟩
    have hu_mem : u ∈ I_R := by
      change (1 : ℂ) ⊗ₜ[ℝ] u ∈ I
      rw [← hu]
      exact I.add_mem hw (hconj w hw)
    have hv_mem : v ∈ I_R := by
      change (1 : ℂ) ⊗ₜ[ℝ] v ∈ I
      rw [← hv]
      exact I.smul_mem (-Complex.I) (I.sub_mem hw (hconj w hw))
    rw [hbot] at hu_mem hv_mem
    have hu0 : u = 0 := hu_mem
    have hv0 : v = 0 := hv_mem
    rw [hu0, TensorProduct.tmul_zero] at hu
    rw [hv0, TensorProduct.tmul_zero] at hv
    exact eq_zero_of_add_sub_conj_zero hu hv
  · right
    have hall : ∀ w : ℂ ⊗[ℝ] L_R, w ∈ I := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul z u =>
        have hu : (1 : ℂ) ⊗ₜ[ℝ] u ∈ I := by
          change u ∈ I_R
          rw [htop]; trivial
        have hsm := I.smul_mem z hu
        rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hsm
      | add w₁ w₂ ih₁ ih₂ =>
        exact I.add_mem ih₁ ih₂
    ext w
    exact ⟨fun _ => trivial, fun _ => hall w⟩

private lemma piece_nondeg (D : RealGradedHodgeLieData L_R) {i : ℤ} {l : ℂ ⊗[ℝ] L_R}
    (hl : l ∈ D.piece i) (horth : ∀ x ∈ D.piece (-i), D.B x l = 0) :
    l = 0 := by
  apply D.B_nondeg.1 l
  intro y
  rcases D.grade_decomp y with ⟨s, c, hc, rfl⟩
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i + j = 0
  · have hj : j = -i := by linarith
    have hcj : c j ∈ D.piece (-i) := hj ▸ hc j
    rw [D.B_symm.eq l (c j)]
    exact horth (c j) hcj
  · exact D.B_grade_ortho hl (hc j) hij

private lemma gr_zero_bracket_mem_highDeg (D : RealGradedHodgeLieData L_R)
    {x y : ℂ ⊗[ℝ] L_R} (hx : x ∈ D.piece 0) (hy : y ∈ D.highDegSubalgebra) :
    ⁅x, y⁆ ∈ D.highDegSubalgebra := by
  let S : LieSubalgebra ℂ (ℂ ⊗[ℝ] L_R) :=
    { carrier := {y ∈ D.highDegSubalgebra | ∀ z ∈ D.piece 0, ⁅z, y⁆ ∈ D.highDegSubalgebra}
      add_mem' := fun {a b} ha hb => ⟨D.highDegSubalgebra.add_mem ha.1 hb.1, fun z hz => by
        rw [lie_addC]; exact D.highDegSubalgebra.add_mem (ha.2 z hz) (hb.2 z hz)⟩
      zero_mem' := ⟨D.highDegSubalgebra.zero_mem, fun z _ => by
        rw [lie_zeroC]; exact D.highDegSubalgebra.zero_mem⟩
      smul_mem' := fun c {a} ha => ⟨D.highDegSubalgebra.smul_mem c ha.1, fun z hz => by
        rw [lie_smulC]; exact D.highDegSubalgebra.smul_mem c (ha.2 z hz)⟩
      lie_mem' := fun {a b} ha hb => ⟨D.highDegSubalgebra.lie_mem ha.1 hb.1, fun z hz => by
        rw [leibniz_lie]
        exact D.highDegSubalgebra.add_mem
          (D.highDegSubalgebra.lie_mem (ha.2 z hz) hb.1)
          (D.highDegSubalgebra.lie_mem ha.1 (hb.2 z hz))⟩ }
  have hle : D.highDegSubalgebra ≤ S := by
    rw [RealGradedHodgeLieData.highDegSubalgebra, LieSubalgebra.lieSpan_le]
    intro g hg
    refine ⟨LieSubalgebra.subset_lieSpan hg, fun z hz => ?_⟩
    rcases hg with ⟨i, hi2, hgi⟩
    have hzg : ⁅z, g⁆ ∈ D.piece i := by
      have := D.bracket_mem hz hgi
      rwa [zero_add] at this
    exact LieSubalgebra.subset_lieSpan ⟨i, hi2, hzg⟩
  exact (hle hy).2 x hx

private lemma conj_mem_highDeg (D : RealGradedHodgeLieData L_R)
    {y : ℂ ⊗[ℝ] L_R} (hy : y ∈ D.highDegSubalgebra) :
    complexConj y ∈ D.highDegSubalgebra := by
  let S : LieSubalgebra ℂ (ℂ ⊗[ℝ] L_R) :=
    { carrier := {y ∈ D.highDegSubalgebra | complexConj y ∈ D.highDegSubalgebra}
      add_mem' := fun {a b} ha hb => ⟨D.highDegSubalgebra.add_mem ha.1 hb.1, by
        rw [map_add]; exact D.highDegSubalgebra.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨D.highDegSubalgebra.zero_mem, by
        rw [map_zero]; exact D.highDegSubalgebra.zero_mem⟩
      smul_mem' := fun c {a} ha => ⟨D.highDegSubalgebra.smul_mem c ha.1, by
        rw [complexConj_smul]; exact D.highDegSubalgebra.smul_mem _ ha.2⟩
      lie_mem' := fun {a b} ha hb => ⟨D.highDegSubalgebra.lie_mem ha.1 hb.1, by
        rw [complexConj_lie]; exact D.highDegSubalgebra.lie_mem ha.2 hb.2⟩ }
  have hle : D.highDegSubalgebra ≤ S := by
    rw [RealGradedHodgeLieData.highDegSubalgebra, LieSubalgebra.lieSpan_le]
    intro g hg
    refine ⟨LieSubalgebra.subset_lieSpan hg, ?_⟩
    rcases hg with ⟨i, hi2, hgi⟩
    have hmi : (2 : ℤ) ≤ |-i| := by simpa [abs_neg] using hi2
    exact LieSubalgebra.subset_lieSpan ⟨-i, hmi, D.conj_piece hgi⟩
  exact (hle hy).2

private lemma conj_mem_highDegOrtho (D : RealGradedHodgeLieData L_R)
    {l : ℂ ⊗[ℝ] L_R} (hl : l ∈ D.highDegOrtho) :
    complexConj l ∈ D.highDegOrtho := by
  intro y hy
  have hyc : complexConj y ∈ D.highDegSubalgebra := conj_mem_highDeg D hy
  have h0 : D.B (complexConj y) l = 0 := hl (complexConj y) hyc
  have hbc := D.B_conj (complexConj y) l
  rw [complexConj_involutive, h0, map_zero] at hbc
  exact hbc

private lemma bracket_mem_highDegOrtho (D : RealGradedHodgeLieData L_R)
    {x l : ℂ ⊗[ℝ] L_R} (hx : x ∈ D.highDegSubalgebra) (hl : l ∈ D.highDegOrtho) :
    ⁅x, l⁆ ∈ D.highDegOrtho := by
  intro y hy
  have h0 := D.B_invariant x y l
  have h1 : D.B ⁅x, y⁆ l = 0 := hl ⁅x, y⁆ (D.highDegSubalgebra.lie_mem hx hy)
  rw [h1] at h0
  exact neg_eq_zero.mp h0.symm

private lemma eq_zero_of_mem_highDegOrtho_of_high_deg (D : RealGradedHodgeLieData L_R)
    {i : ℤ} (hi : (2 : ℤ) ≤ |i|) {l : ℂ ⊗[ℝ] L_R}
    (hl_orth : l ∈ D.highDegOrtho) (hl_gr : l ∈ D.piece i) :
    l = 0 := by
  apply piece_nondeg D hl_gr
  intro x hx
  have hmi : (2 : ℤ) ≤ |-i| := by simpa [abs_neg] using hi
  have hxK : x ∈ D.highDegSubalgebra := LieSubalgebra.subset_lieSpan ⟨-i, hmi, hx⟩
  exact hl_orth x hxK

private def elemCentralizerC (s : ℂ ⊗[ℝ] L_R) : LieSubalgebra ℂ (ℂ ⊗[ℝ] L_R) where
  carrier := {b | ⁅s, b⁆ = 0}
  add_mem' {u v} hu hv := by
    change ⁅s, u + v⁆ = 0
    have hu' : ⁅s, u⁆ = 0 := hu
    have hv' : ⁅s, v⁆ = 0 := hv
    rw [lie_addC, hu', hv', add_zero]
  zero_mem' := by change ⁅s, (0 : ℂ ⊗[ℝ] L_R)⁆ = 0; exact lie_zeroC s
  smul_mem' c {u} hu := by
    change ⁅s, c • u⁆ = 0
    have hu' : ⁅s, u⁆ = 0 := hu
    rw [lie_smulC, hu', smul_zero]
  lie_mem' {u v} hu hv := by
    change ⁅s, ⁅u, v⁆⁆ = 0
    have hu' : ⁅s, u⁆ = 0 := hu
    have hv' : ⁅s, v⁆ = 0 := hv
    rw [leibniz_lie, hu', hv', zero_lie, lie_zeroC, add_zero]

private lemma lieSpan_commute_of_gens_commuteC
    {S T : Set (ℂ ⊗[ℝ] L_R)} (hST : ∀ s ∈ S, ∀ t ∈ T, ⁅s, t⁆ = 0) :
    ∀ a ∈ LieSubalgebra.lieSpan ℂ (ℂ ⊗[ℝ] L_R) S,
      ∀ b ∈ LieSubalgebra.lieSpan ℂ (ℂ ⊗[ℝ] L_R) T, ⁅a, b⁆ = 0 := by
  have hRight : ∀ s ∈ S, ∀ b ∈ LieSubalgebra.lieSpan ℂ (ℂ ⊗[ℝ] L_R) T, ⁅s, b⁆ = 0 := by
    intro s hs
    have hle : LieSubalgebra.lieSpan ℂ (ℂ ⊗[ℝ] L_R) T ≤ elemCentralizerC s := by
      rw [LieSubalgebra.lieSpan_le]
      intro t ht
      exact hST s hs t ht
    intro b hb
    exact hle hb
  intro a ha b hb
  have hle : LieSubalgebra.lieSpan ℂ (ℂ ⊗[ℝ] L_R) S ≤ elemCentralizerC b := by
    rw [LieSubalgebra.lieSpan_le]
    intro s hs
    change ⁅b, s⁆ = 0
    rw [← lie_skew, hRight s hs b hb, neg_zero]
  have hba : ⁅b, a⁆ = 0 := hle ha
  rw [← lie_skew, hba, neg_zero]

private lemma lie_mem_sup_of_commuteC
    (A B' : LieSubalgebra ℂ (ℂ ⊗[ℝ] L_R))
    (hcomm : ∀ a ∈ A, ∀ b ∈ B', ⁅a, b⁆ = 0)
    {x y : ℂ ⊗[ℝ] L_R}
    (hx : x ∈ (A : Submodule ℂ (ℂ ⊗[ℝ] L_R)) ⊔ (B' : Submodule ℂ (ℂ ⊗[ℝ] L_R)))
    (hy : y ∈ (A : Submodule ℂ (ℂ ⊗[ℝ] L_R)) ⊔ (B' : Submodule ℂ (ℂ ⊗[ℝ] L_R))) :
    ⁅x, y⁆ ∈ (A : Submodule ℂ (ℂ ⊗[ℝ] L_R)) ⊔ (B' : Submodule ℂ (ℂ ⊗[ℝ] L_R)) := by
  rcases Submodule.mem_sup.mp hx with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  have h12 : ⁅a₁, b₂⁆ = 0 := hcomm a₁ ha₁ b₂ hb₂
  have h21 : ⁅b₁, a₂⁆ = 0 := by
    rw [← lie_skew, neg_eq_zero]
    exact hcomm a₂ ha₂ b₁ hb₁
  have hbr : ⁅a₁ + b₁, a₂ + b₂⁆ = ⁅a₁, a₂⁆ + ⁅b₁, b₂⁆ := by
    rw [add_lie, lie_addC, lie_addC, h12, h21, add_zero, zero_add]
  rw [hbr]
  exact Submodule.add_mem_sup (A.lie_mem ha₁ ha₂) (B'.lie_mem hb₁ hb₂)

theorem graded_simple_lie_generated_by_high_degrees_proof
    [LieAlgebra.IsSimple ℝ L_R]
    (D : RealGradedHodgeLieData L_R)
    (hsplit_pos : D.piece 1 ≤ D.Kpiece 1 ⊔ D.Lpiece 1)
    (hsplit_neg : D.piece (-1) ≤ D.Kpiece (-1) ⊔ D.Lpiece (-1)) :
    D.highDegSubalgebra = ⊤ := by
  set K := D.highDegSubalgebra
  set K1 := D.Kpiece 1
  set Km1 := D.Kpiece (-1)
  set L1 := D.Lpiece 1
  set Lm1 := D.Lpiece (-1)
  have hK1_L1 : ∀ a ∈ K1, ∀ b ∈ L1, ⁅a, b⁆ = 0 := by
    intro a ha b hb
    have horth : ⁅a, b⁆ ∈ D.highDegOrtho := bracket_mem_highDegOrtho D ha.1 hb.1
    have hgr2 : ⁅a, b⁆ ∈ D.piece 2 := by
      have := D.bracket_mem ha.2 hb.2
      norm_num at this
      exact this
    exact eq_zero_of_mem_highDegOrtho_of_high_deg D (by norm_num) horth hgr2
  have hKm1_Lm1 : ∀ a ∈ Km1, ∀ b ∈ Lm1, ⁅a, b⁆ = 0 := by
    intro a ha b hb
    have horth : ⁅a, b⁆ ∈ D.highDegOrtho := bracket_mem_highDegOrtho D ha.1 hb.1
    have hgrm2 : ⁅a, b⁆ ∈ D.piece (-2) := by
      have := D.bracket_mem ha.2 hb.2
      norm_num at this
      exact this
    exact eq_zero_of_mem_highDegOrtho_of_high_deg D (by norm_num) horth hgrm2
  have hK1_Lm1 : ∀ a ∈ K1, ∀ b ∈ Lm1, ⁅a, b⁆ = 0 := by
    intro a ha b hb
    have hgr0 : ⁅a, b⁆ ∈ D.piece 0 := by
      have := D.bracket_mem ha.2 hb.2
      norm_num at this
      exact this
    apply piece_nondeg D hgr0
    intro c hc
    have hc0 : c ∈ D.piece 0 := by simpa using hc
    have hinv_ac : D.B ⁅a, c⁆ b = -D.B c ⁅a, b⁆ := D.B_invariant a c b
    have hcaK : ⁅c, a⁆ ∈ K := gr_zero_bracket_mem_highDeg D hc0 ha.1
    have hacK : ⁅a, c⁆ ∈ K := by
      rw [← lie_skew]
      exact K.neg_mem hcaK
    have h0 : D.B ⁅a, c⁆ b = 0 := hb.1 ⁅a, c⁆ hacK
    rw [h0] at hinv_ac
    exact neg_eq_zero.mp hinv_ac.symm
  have hKm1_L1 : ∀ a ∈ Km1, ∀ b ∈ L1, ⁅a, b⁆ = 0 := by
    intro a ha b hb
    have hgr0 : ⁅a, b⁆ ∈ D.piece 0 := by
      have := D.bracket_mem ha.2 hb.2
      norm_num at this
      exact this
    apply piece_nondeg D hgr0
    intro c hc
    have hc0 : c ∈ D.piece 0 := by simpa using hc
    have hinv_ac : D.B ⁅a, c⁆ b = -D.B c ⁅a, b⁆ := D.B_invariant a c b
    have hcaK : ⁅c, a⁆ ∈ K := gr_zero_bracket_mem_highDeg D hc0 ha.1
    have hacK : ⁅a, c⁆ ∈ K := by
      rw [← lie_skew]
      exact K.neg_mem hcaK
    have h0 : D.B ⁅a, c⁆ b = 0 := hb.1 ⁅a, c⁆ hacK
    rw [h0] at hinv_ac
    exact neg_eq_zero.mp hinv_ac.symm
  set A : LieSubalgebra ℂ (ℂ ⊗[ℝ] L_R) :=
    LieSubalgebra.lieSpan ℂ (ℂ ⊗[ℝ] L_R) ((K1 : Set (ℂ ⊗[ℝ] L_R)) ∪ (Km1 : Set (ℂ ⊗[ℝ] L_R)))
  set B' : LieSubalgebra ℂ (ℂ ⊗[ℝ] L_R) :=
    LieSubalgebra.lieSpan ℂ (ℂ ⊗[ℝ] L_R) ((L1 : Set (ℂ ⊗[ℝ] L_R)) ∪ (Lm1 : Set (ℂ ⊗[ℝ] L_R)))
  have hAB_comm : ∀ a ∈ A, ∀ b ∈ B', ⁅a, b⁆ = 0 := by
    apply lieSpan_commute_of_gens_commuteC
    intro a ha b hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hK1_L1 a ha b hb
    · exact hK1_Lm1 a ha b hb
    · exact hKm1_L1 a ha b hb
    · exact hKm1_Lm1 a ha b hb
  have hAB_top : (A : Submodule ℂ (ℂ ⊗[ℝ] L_R)) ⊔ (B' : Submodule ℂ (ℂ ⊗[ℝ] L_R)) = ⊤ := by
    let AB : LieSubalgebra ℂ (ℂ ⊗[ℝ] L_R) :=
      { toSubmodule := (A : Submodule ℂ (ℂ ⊗[ℝ] L_R)) ⊔ (B' : Submodule ℂ (ℂ ⊗[ℝ] L_R))
        lie_mem' := fun hx hy => lie_mem_sup_of_commuteC A B' hAB_comm hx hy }
    have hle : LieSubalgebra.lieSpan ℂ (ℂ ⊗[ℝ] L_R)
        ((D.piece 1 : Set (ℂ ⊗[ℝ] L_R)) ∪ (D.piece (-1) : Set (ℂ ⊗[ℝ] L_R))) ≤ AB := by
      rw [LieSubalgebra.lieSpan_le]
      intro x hx
      rcases hx with hx1 | hxm1
      · rcases Submodule.mem_sup.mp (hsplit_pos hx1) with ⟨a, ha, b, hb, rfl⟩
        exact Submodule.add_mem_sup
          (LieSubalgebra.subset_lieSpan (Or.inl ha))
          (LieSubalgebra.subset_lieSpan (Or.inl hb))
      · rcases Submodule.mem_sup.mp (hsplit_neg hxm1) with ⟨a, ha, b, hb, rfl⟩
        exact Submodule.add_mem_sup
          (LieSubalgebra.subset_lieSpan (Or.inr ha))
          (LieSubalgebra.subset_lieSpan (Or.inr hb))
    rw [D.gen_deg_one] at hle
    exact top_le_iff.mp hle
  let B_ideal : LieIdeal ℂ (ℂ ⊗[ℝ] L_R) :=
    { toSubmodule := (B' : Submodule ℂ (ℂ ⊗[ℝ] L_R))
      lie_mem := fun {x b} hb => by
        have hx : x ∈ (A : Submodule ℂ (ℂ ⊗[ℝ] L_R)) ⊔ (B' : Submodule ℂ (ℂ ⊗[ℝ] L_R)) := by
          rw [hAB_top]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨a, ha, b₀, hb₀, rfl⟩
        rw [add_lie, hAB_comm a ha b hb, zero_add]
        exact B'.lie_mem hb₀ hb }
  -- `B_ideal` is invariant under complex conjugation, so real simplicity of `L_R` forces
  -- `B_ideal = ⊥ ∨ B_ideal = ⊤`.
  have hB_conj : ∀ w ∈ B_ideal, complexConj w ∈ B_ideal := by
    let S : LieSubalgebra ℂ (ℂ ⊗[ℝ] L_R) :=
      { carrier := {w ∈ B' | complexConj w ∈ B'}
        add_mem' := fun {u v} hu hv => ⟨B'.add_mem hu.1 hv.1, by
          rw [map_add]; exact B'.add_mem hu.2 hv.2⟩
        zero_mem' := ⟨B'.zero_mem, by rw [map_zero]; exact B'.zero_mem⟩
        smul_mem' := fun c {u} hu => ⟨B'.smul_mem c hu.1, by
          rw [complexConj_smul]; exact B'.smul_mem _ hu.2⟩
        lie_mem' := fun {u v} hu hv => ⟨B'.lie_mem hu.1 hv.1, by
          rw [complexConj_lie]; exact B'.lie_mem hu.2 hv.2⟩ }
    have hle : B' ≤ S := by
      rw [LieSubalgebra.lieSpan_le]
      intro g hg
      refine ⟨LieSubalgebra.subset_lieSpan hg, ?_⟩
      rcases hg with hg1 | hgm1
      · refine LieSubalgebra.subset_lieSpan (Or.inr ⟨conj_mem_highDegOrtho D hg1.1, ?_⟩)
        exact D.conj_piece hg1.2
      · refine LieSubalgebra.subset_lieSpan (Or.inl ⟨conj_mem_highDegOrtho D hgm1.1, ?_⟩)
        have h := D.conj_piece hgm1.2
        simpa using h
    intro w hw
    exact (hle hw).2
  rcases D.level_ge_three with ⟨k₀, x, hk₀3, hx_gr, hx_ne⟩
  have hk₀2 : (2 : ℤ) ≤ |k₀| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hxK : x ∈ K := LieSubalgebra.subset_lieSpan ⟨k₀, hk₀2, hx_gr⟩
  have hx_comm_B' : ∀ b ∈ B', ⁅x, b⁆ = 0 := by
    have hle : B' ≤ elemCentralizerC x := by
      rw [LieSubalgebra.lieSpan_le]
      intro b hb
      rcases hb with hb1 | hbm1
      · have horth : ⁅x, b⁆ ∈ D.highDegOrtho := bracket_mem_highDegOrtho D hxK hb1.1
        have hgr : ⁅x, b⁆ ∈ D.piece (k₀ + 1) := D.bracket_mem hx_gr hb1.2
        have habs : (2 : ℤ) ≤ |k₀ + 1| := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        exact eq_zero_of_mem_highDegOrtho_of_high_deg D habs horth hgr
      · have horth : ⁅x, b⁆ ∈ D.highDegOrtho := bracket_mem_highDegOrtho D hxK hbm1.1
        have hgr : ⁅x, b⁆ ∈ D.piece (k₀ + (-1)) := D.bracket_mem hx_gr hbm1.2
        have habs : (2 : ℤ) ≤ |k₀ + (-1)| := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        exact eq_zero_of_mem_highDegOrtho_of_high_deg D habs horth hgr
    exact fun b hb => hle hb
  have hB_bot : B_ideal = ⊥ := by
    rcases real_ideal_dichotomy_of_conj_inv B_ideal hB_conj with hbot | htop
    · exact hbot
    · exfalso
      apply hx_ne
      apply eq_zero_of_forall_lie_eq_zero_complex
      intro y
      have hy : y ∈ B' := by
        change y ∈ (B_ideal : Submodule ℂ (ℂ ⊗[ℝ] L_R))
        rw [htop]
        trivial
      exact hx_comm_B' y hy
  have hL1_bot : L1 = ⊥ := by
    rw [eq_bot_iff]
    intro b hb
    have hbB : b ∈ B_ideal := LieSubalgebra.subset_lieSpan (Or.inl hb)
    rw [hB_bot] at hbB
    exact hbB
  have hLm1_bot : Lm1 = ⊥ := by
    rw [eq_bot_iff]
    intro b hb
    have hbB : b ∈ B_ideal := LieSubalgebra.subset_lieSpan (Or.inr hb)
    rw [hB_bot] at hbB
    exact hbB
  have hgr1_K : (D.piece 1 : Set (ℂ ⊗[ℝ] L_R)) ⊆ (K : Set (ℂ ⊗[ℝ] L_R)) := by
    intro y hy
    have hy' := hsplit_pos hy
    rw [hL1_bot, sup_bot_eq] at hy'
    exact hy'.1
  have hgrm1_K : (D.piece (-1) : Set (ℂ ⊗[ℝ] L_R)) ⊆ (K : Set (ℂ ⊗[ℝ] L_R)) := by
    intro y hy
    have hy' := hsplit_neg hy
    rw [hLm1_bot, sup_bot_eq] at hy'
    exact hy'.1
  rw [eq_top_iff, ← D.gen_deg_one, LieSubalgebra.lieSpan_le]
  exact Set.union_subset hgr1_K hgrm1_K

/-- Every element of `D.highDegSubalgebra` decomposes as a finite sum of homogeneous pieces
in `D.Kpiece i = D.highDegSubalgebra ⊓ D.piece i`. -/
private lemma highDegSubalgebra_graded_decomp (D : RealGradedHodgeLieData L_R)
    {y : ℂ ⊗[ℝ] L_R} (hy : y ∈ D.highDegSubalgebra) :
    ∃ (s : Finset ℤ) (c : ℤ → ℂ ⊗[ℝ] L_R), (∀ i, c i ∈ D.Kpiece i) ∧ y = s.sum c := by
  classical
  let S : LieSubalgebra ℂ (ℂ ⊗[ℝ] L_R) :=
    { carrier := { z | ∃ (s : Finset ℤ) (c : ℤ → ℂ ⊗[ℝ] L_R),
        (∀ i, c i ∈ D.Kpiece i) ∧ z = s.sum c }
      zero_mem' := ⟨∅, fun _ => 0, fun _ => (D.Kpiece _).zero_mem, by simp⟩
      add_mem' := fun {a b} ha hb => by
        rcases ha with ⟨s₁, c₁, hc₁, rfl⟩
        rcases hb with ⟨s₂, c₂, hc₂, rfl⟩
        refine ⟨s₁ ∪ s₂, fun i => (if i ∈ s₁ then c₁ i else 0) + (if i ∈ s₂ then c₂ i else 0),
          fun i => (D.Kpiece i).add_mem (by split_ifs <;> [exact hc₁ i; exact (D.Kpiece i).zero_mem])
            (by split_ifs <;> [exact hc₂ i; exact (D.Kpiece i).zero_mem]), ?_⟩
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_filter]
          have hf : (s₁ ∪ s₂).filter (fun i => i ∈ s₁) = s₁ := by
            ext i; simp
          rw [hf]
        · rw [← Finset.sum_filter]
          have hf : (s₁ ∪ s₂).filter (fun i => i ∈ s₂) = s₂ := by
            ext i; simp
          rw [hf]
      smul_mem' := fun α {a} ha => by
        rcases ha with ⟨s, c, hc, rfl⟩
        refine ⟨s, fun i => α • c i, fun i => (D.Kpiece i).smul_mem α (hc i), ?_⟩
        rw [Finset.smul_sum]
      lie_mem' := fun {a b} ha hb => by
        rcases ha with ⟨s₁, c₁, hc₁, rfl⟩
        rcases hb with ⟨s₂, c₂, hc₂, rfl⟩
        let P : Finset (ℤ × ℤ) := s₁ ×ˢ s₂
        let s : Finset ℤ := P.image (fun p => p.1 + p.2)
        let c : ℤ → ℂ ⊗[ℝ] L_R := fun k =>
          ∑ p ∈ P.filter (fun p => p.1 + p.2 = k), ⁅c₁ p.1, c₂ p.2⁆
        refine ⟨s, c, fun k => ?_, ?_⟩
        · refine (D.Kpiece k).sum_mem fun p hp => ?_
          have hk : p.1 + p.2 = k := (Finset.mem_filter.mp hp).2
          refine ⟨D.highDegSubalgebra.lie_mem (hc₁ p.1).1 (hc₂ p.2).1, ?_⟩
          rw [← hk]
          exact D.bracket_mem (hc₁ p.1).2 (hc₂ p.2).2
        · have hlie_sum : ⁅∑ i ∈ s₁, c₁ i, ∑ j ∈ s₂, c₂ j⁆ =
              ∑ p ∈ P, ⁅c₁ p.1, c₂ p.2⁆ := by
            rw [Finset.sum_product]
            have hleft : ∀ x : ℂ ⊗[ℝ] L_R, ⁅x, ∑ j ∈ s₂, c₂ j⁆ = ∑ j ∈ s₂, ⁅x, c₂ j⁆ := by
              intro x
              induction s₂ using Finset.induction_on with
              | empty => simp [lie_zeroC]
              | insert a t ha ih => rw [Finset.sum_insert ha, lie_addC, ih, Finset.sum_insert ha]
            have hright : ∀ (t : Finset ℤ) (y : ℂ ⊗[ℝ] L_R),
                ⁅∑ i ∈ t, c₁ i, y⁆ = ∑ i ∈ t, ⁅c₁ i, y⁆ := by
              intro t y
              induction t using Finset.induction_on with
              | empty => simp
              | insert a t' ha ih => rw [Finset.sum_insert ha, add_lie, ih, Finset.sum_insert ha]
            rw [hright s₁]
            refine Finset.sum_congr rfl fun i _ => hleft (c₁ i)
          rw [hlie_sum]
          exact (Finset.sum_fiberwise_of_maps_to
            (fun p hp => Finset.mem_image_of_mem (fun q : ℤ × ℤ => q.1 + q.2) hp) _).symm }
  have hle : D.highDegSubalgebra ≤ S := by
    rw [RealGradedHodgeLieData.highDegSubalgebra, LieSubalgebra.lieSpan_le]
    intro g hg
    rcases hg with ⟨i₀, hi2, hgi⟩
    refine ⟨{i₀}, fun i => if i = i₀ then g else 0, fun i => ?_, by simp⟩
    dsimp only
    split_ifs with h
    · subst h
      exact ⟨LieSubalgebra.subset_lieSpan ⟨i, hi2, hgi⟩, hgi⟩
    · exact (D.Kpiece i).zero_mem
  exact hle hy

/-- **Section 4.5 (polarized Hodge-Hermitian splitting in Corollary 4.6)**:
In a finite-dimensional real Lie algebra with `RealGradedHodgeLieData`, definiteness of
`(x, y) ↦ B(x, conj y)` on `L^1` implies `L^1 ≤ K^1 ⊔ (K^⊥)^1` and
`L^{-1} ≤ K^{-1} ⊔ (K^⊥)^{-1}`. -/
theorem hodge_piece_split_of_definite_proof
    [Module.Finite ℝ L_R]
    (D : RealGradedHodgeLieData L_R)
    (hdef : ∀ x ∈ D.piece 1, x ≠ 0 → D.B x (complexConj x) ≠ 0) :
    D.piece 1 ≤ D.Kpiece 1 ⊔ D.Lpiece 1 ∧
    D.piece (-1) ≤ D.Kpiece (-1) ⊔ D.Lpiece (-1) := by
  -- Step 1: `Kpiece 1 ⊓ Lpiece 1 = ⊥` from definiteness `hdef`.
  have hinf : D.Kpiece 1 ⊓ D.Lpiece 1 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hxK : x ∈ D.highDegSubalgebra := hx.1.1
    have hx1 : x ∈ D.piece 1 := hx.1.2
    have hxO : x ∈ D.highDegOrtho := hx.2.1
    have hcxK : complexConj x ∈ D.highDegSubalgebra := conj_mem_highDeg D hxK
    have hB0 : D.B x (complexConj x) = 0 := by
      rw [D.B_symm.eq]
      exact hxO (complexConj x) hcxK
    by_contra hne
    exact hdef x hx1 hne hB0
  -- Step 2: `finrank ℂ (Kpiece (-1)) = finrank ℂ (Kpiece 1)` via `ℝ`-linear conjugation equivalence.
  have hconj_finrank : Module.finrank ℂ (D.Kpiece (-1)) = Module.finrank ℂ (D.Kpiece 1) := by
    let eR : D.Kpiece 1 ≃ₗ[ℝ] D.Kpiece (-1) :=
      { toFun := fun x => ⟨complexConj x.1, ⟨conj_mem_highDeg D x.2.1, D.conj_piece x.2.2⟩⟩
        invFun := fun y => ⟨complexConj y.1, ⟨conj_mem_highDeg D y.2.1, by
          have h := D.conj_piece y.2.2
          simpa using h⟩⟩
        left_inv := fun x => Subtype.ext (complexConj_involutive x.1)
        right_inv := fun y => Subtype.ext (complexConj_involutive y.1)
        map_add' := fun x y => Subtype.ext (map_add complexConj x.1 y.1)
        map_smul' := fun r x => Subtype.ext (map_smul complexConj r x.1) }
    have hR : Module.finrank ℝ (D.Kpiece 1) = Module.finrank ℝ (D.Kpiece (-1)) := eR.finrank_eq
    have h1 := Module.finrank_mul_finrank ℝ ℂ (D.Kpiece 1)
    have h2 := Module.finrank_mul_finrank ℝ ℂ (D.Kpiece (-1))
    rw [Complex.finrank_real_complex] at h1 h2
    omega
  -- Step 3: Pairing `Φ : D.piece 1 →ₗ[ℂ] Module.Dual ℂ (D.Kpiece (-1))` has kernel `≃ Lpiece 1`.
  let Φ : D.piece 1 →ₗ[ℂ] Module.Dual ℂ (D.Kpiece (-1)) :=
    { toFun := fun x =>
        { toFun := fun y => D.B y.1 x.1
          map_add' := fun y₁ y₂ => by simp
          map_smul' := fun c y => by simp }
      map_add' := fun x₁ x₂ => by ext y; simp
      map_smul' := fun c x => by ext y; simp }
  have hker_equiv : LinearMap.ker Φ ≃ₗ[ℂ] D.Lpiece 1 :=
    { toFun := fun x => ⟨x.1.1, ⟨fun y hy => by
        rcases highDegSubalgebra_graded_decomp D hy with ⟨s, c, hc, rfl⟩
        rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i = -1
        · subst hi
          have h0 : Φ x.1 ⟨c (-1), hc (-1)⟩ = 0 := by
            have hx0 : Φ x.1 = 0 := x.2
            rw [hx0]
            rfl
          exact h0
        · exact D.B_grade_ortho (hc i).2 x.1.2 (by omega),
        x.1.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.2⟩, by
        ext y
        exact z.2.1 y.1 y.2.1⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_rk : Module.finrank ℂ (LinearMap.ker Φ) = Module.finrank ℂ (D.Lpiece 1) :=
    hker_equiv.finrank_eq
  have hrange_le : Module.finrank ℂ (LinearMap.range Φ) ≤ Module.finrank ℂ (D.Kpiece (-1)) := by
    calc
      Module.finrank ℂ (LinearMap.range Φ)
          ≤ Module.finrank ℂ (Module.Dual ℂ (D.Kpiece (-1))) := Submodule.finrank_le _
      _ = Module.finrank ℂ (D.Kpiece (-1)) := Subspace.dual_finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  -- Step 4: `Kpiece 1 ⊔ Lpiece 1 = D.piece 1` by finrank comparison.
  have hsup_le : D.Kpiece 1 ⊔ D.Lpiece 1 ≤ D.piece 1 :=
    sup_le inf_le_right inf_le_right
  have hsup_rk := Submodule.finrank_sup_add_finrank_inf_eq (D.Kpiece 1) (D.Lpiece 1)
  rw [hinf, finrank_bot, add_zero] at hsup_rk
  have hpos_eq : D.Kpiece 1 ⊔ D.Lpiece 1 = D.piece 1 :=
    Submodule.eq_of_le_of_finrank_le hsup_le (by omega)
  have hpos : D.piece 1 ≤ D.Kpiece 1 ⊔ D.Lpiece 1 := hpos_eq.ge
  -- Step 5: Deduce `D.piece (-1) ≤ D.Kpiece (-1) ⊔ D.Lpiece (-1)` by complex conjugation.
  have hneg : D.piece (-1) ≤ D.Kpiece (-1) ⊔ D.Lpiece (-1) := by
    intro y hy
    have hcy : complexConj y ∈ D.piece 1 := by
      have h := D.conj_piece hy
      simpa using h
    rcases Submodule.mem_sup.mp (hpos hcy) with ⟨k, hk, l, hl, hkl⟩
    have hy_eq : y = complexConj k + complexConj l := by
      have h1 := congrArg complexConj hkl
      rw [complexConj_involutive, map_add] at h1
      exact h1.symm
    rw [hy_eq]
    exact Submodule.add_mem_sup
      ⟨conj_mem_highDeg D hk.1, D.conj_piece hk.2⟩
      ⟨conj_mem_highDegOrtho D hl.1, D.conj_piece hl.2⟩
  exact ⟨hpos, hneg⟩

end RealGradedSimpleLie

/-! ### Section 4.5 Descending Ideal Chain and Scalar Extension -/

section DescendingIdealChain

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

private lemma descendingIdealChain_succ_le (A : Submodule k L) (n : ℕ) :
    descendingIdealChain A (n + 1) ≤ descendingIdealChain A n :=
  fun _ hx => hx.1

private lemma descendingIdealChain_antitone (A : Submodule k L) :
    Antitone (descendingIdealChain A) :=
  antitone_nat_of_succ_le (descendingIdealChain_succ_le A)

private lemma ideal_le_descendingIdealChain (A : Submodule k L) (J : LieIdeal k L)
    (hJA : (J : Submodule k L) ≤ A) :
    ∀ n : ℕ, (J : Submodule k L) ≤ descendingIdealChain A n
  | 0 => hJA
  | n + 1 => fun _ hx => ⟨ideal_le_descendingIdealChain A J hJA n hx,
      fun _ => ideal_le_descendingIdealChain A J hJA n (J.lie_mem hx)⟩

private lemma descendingIdealChain_eq_of_stabilized (A : Submodule k L) {n : ℕ}
    (hstab : descendingIdealChain A (n + 1) = descendingIdealChain A n) :
    ∀ m : ℕ, n ≤ m → descendingIdealChain A m = descendingIdealChain A n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    change descendingIdealStep (descendingIdealChain A j) = descendingIdealChain A n
    rw [ih]
    exact hstab

private lemma descendingIdealChain_stabilizes [Module.Finite k L] (A : Submodule k L) :
    descendingIdealChain A (Module.finrank k L + 1) =
      descendingIdealChain A (Module.finrank k L) := by
  by_contra hne
  have hstrict : ∀ j ≤ Module.finrank k L,
      descendingIdealChain A (j + 1) < descendingIdealChain A j := by
    intro j hj
    refine lt_of_le_of_ne (descendingIdealChain_succ_le A j) (fun heq => hne ?_)
    have h1 := descendingIdealChain_eq_of_stabilized A heq (Module.finrank k L) hj
    have h2 := descendingIdealChain_eq_of_stabilized A heq (Module.finrank k L + 1)
      (Nat.le_succ_of_le hj)
    rw [h1, h2]
  have hdec : ∀ j ≤ Module.finrank k L + 1,
      Module.finrank k (descendingIdealChain A j) + j ≤
        Module.finrank k (descendingIdealChain A 0) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m ≤ Module.finrank k L := Nat.le_of_succ_le_succ hm
      have hlt : Module.finrank k (descendingIdealChain A (m + 1)) <
          Module.finrank k (descendingIdealChain A m) :=
        Submodule.finrank_lt_finrank_of_lt (hstrict m hm')
      have ihm := ih (Nat.le_succ_of_le hm')
      omega
  have hfinal := hdec (Module.finrank k L + 1) le_rfl
  have hA_le : Module.finrank k (descendingIdealChain A 0) ≤ Module.finrank k L :=
    Submodule.finrank_le A
  omega

private noncomputable def largestIdealIn [Module.Finite k L] (A : Submodule k L) :
    LieIdeal k L where
  toSubmodule := descendingIdealChain A (Module.finrank k L)
  lie_mem {y x} hx := by
    have hstab := descendingIdealChain_stabilizes A
    have hx' : x ∈ descendingIdealChain A (Module.finrank k L + 1) := by rw [hstab]; exact hx
    exact hx'.2 y

private def baseChangeSubmodule (E : Type*) [Field E] [Algebra k E] (A : Submodule k L) :
    Submodule E (E ⊗[k] L) :=
  Submodule.span E (Set.range (fun a : A => (1 : E) ⊗ₜ[k] (a : L)))

private noncomputable def tensorCoord {E : Type*} [Field E] [Algebra k E]
    {ι : Type*} (b : Module.Basis ι k E) (i : ι) : (E ⊗[k] L) →ₗ[k] L :=
  (TensorProduct.lid k L).toLinearMap.comp (LinearMap.rTensor L (b.coord i))

private lemma tensorCoord_tmul {E : Type*} [Field E] [Algebra k E]
    {ι : Type*} (b : Module.Basis ι k E) (i : ι) (e : E) (x : L) :
    tensorCoord b i (e ⊗ₜ[k] x) = (b.coord i e) • x := by
  simp [tensorCoord]

private lemma tmul_mem_baseChangeSubmodule {E : Type*} [Field E] [Algebra k E]
    (A : Submodule k L) (e : E) {a : L} (ha : a ∈ A) :
    e ⊗ₜ[k] a ∈ baseChangeSubmodule E A := by
  have h1 : (1 : E) ⊗ₜ[k] a ∈ baseChangeSubmodule E A :=
    Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
  have hsmul := (baseChangeSubmodule E A).smul_mem e h1
  rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hsmul

private lemma exists_finset_tensor_eq_sum_coord
    {E : Type*} [Field E] [Algebra k E]
    {ι : Type*} (b : Module.Basis ι k E) (z : E ⊗[k] L) :
    ∃ s : Finset ι, (∀ i, i ∉ s → tensorCoord b i z = 0) ∧
      z = ∑ i ∈ s, (b i) ⊗ₜ[k] (tensorCoord b i z) := by
  classical
  induction z using TensorProduct.inductionOn with
  | tmul e v =>
    refine ⟨(b.repr e).support, ?_, ?_⟩
    · intro i hi
      rw [tensorCoord_tmul]
      have h0 : b.coord i e = 0 := by
        simpa [Module.Basis.coord_apply, Finsupp.mem_support_iff] using hi
      rw [h0, zero_smul]
    · have he : e = ∑ i ∈ (b.repr e).support, (b.coord i e) • b i := by
        simpa [Module.Basis.coord_apply, Finsupp.linearCombination_apply, Finsupp.sum] using
          (b.linearCombination_repr e).symm
      conv_lhs => rw [he]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tensorCoord_tmul, TensorProduct.smul_tmul]
  | add x y ihx ihy =>
    rcases ihx with ⟨sx, hsx0, hxz⟩
    rcases ihy with ⟨sy, hsy0, hyz⟩
    refine ⟨sx ∪ sy, ?_, ?_⟩
    · intro i hi
      rw [Finset.mem_union, not_or] at hi
      rw [map_add, hsx0 i hi.1, hsy0 i hi.2, add_zero]
    · have hx' : x = ∑ i ∈ sx ∪ sy, (b i) ⊗ₜ[k] (tensorCoord b i x) := by
        conv_lhs => rw [hxz]
        refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
        rw [hsx0 i hi, TensorProduct.tmul_zero]
      have hy' : y = ∑ i ∈ sx ∪ sy, (b i) ⊗ₜ[k] (tensorCoord b i y) := by
        conv_lhs => rw [hyz]
        refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
        rw [hsy0 i hi, TensorProduct.tmul_zero]
      conv_lhs => rw [hx', hy']
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, TensorProduct.tmul_add]

private lemma mem_baseChangeSubmodule_iff
    {E : Type*} [Field E] [Algebra k E]
    (A : Submodule k L) {ι : Type*} (b : Module.Basis ι k E) (z : E ⊗[k] L) :
    z ∈ baseChangeSubmodule E A ↔ ∀ i : ι, tensorCoord b i z ∈ A := by
  constructor
  · intro hz
    let S : Submodule E (E ⊗[k] L) :=
      { carrier := {x : E ⊗[k] L | ∀ i : ι, tensorCoord b i x ∈ A}
        add_mem' := fun {x y} hx hy i => by rw [map_add]; exact A.add_mem (hx i) (hy i)
        zero_mem' := fun i => by simp
        smul_mem' := fun c {x} hx i => by
          rcases exists_finset_tensor_eq_sum_coord b x with ⟨s, _, hxsum⟩
          have hcx : c • x = ∑ j ∈ s, (c * b j) ⊗ₜ[k] (tensorCoord b j x) := by
            conv_lhs => rw [hxsum]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [TensorProduct.smul_tmul', smul_eq_mul]
          rw [hcx, map_sum]
          refine A.sum_mem fun j _ => ?_
          rw [tensorCoord_tmul]
          exact A.smul_mem (b.coord i (c * b j)) (hx j) }
    have hle : baseChangeSubmodule E A ≤ S := by
      rw [baseChangeSubmodule, Submodule.span_le]
      rintro _ ⟨a, rfl⟩ i
      change tensorCoord b i ((1 : E) ⊗ₜ[k] (a : L)) ∈ A
      rw [tensorCoord_tmul]
      exact A.smul_mem (b.coord i 1) a.2
    exact hle hz
  · intro hz
    rcases exists_finset_tensor_eq_sum_coord b z with ⟨s, _, hzsum⟩
    rw [hzsum]
    exact Submodule.sum_mem _ fun i _ => tmul_mem_baseChangeSubmodule A (b i) (hz i)

private lemma tensorCoord_lie_one_tmul
    {E : Type*} [Field E] [Algebra k E]
    {ι : Type*} (b : Module.Basis ι k E) (i : ι) (y : L) (z : E ⊗[k] L) :
    tensorCoord b i ⁅(1 : E) ⊗ₜ[k] y, z⁆ = ⁅y, tensorCoord b i z⁆ := by
  induction z using TensorProduct.inductionOn with
  | tmul e x =>
    have hbr : ⁅(1 : E) ⊗ₜ[k] y, e ⊗ₜ[k] x⁆ = e ⊗ₜ[k] ⁅y, x⁆ := by
      simp [LieAlgebra.ExtendScalars.bracket_tmul]
    rw [hbr, tensorCoord_tmul, tensorCoord_tmul, lie_smul]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [lie_add, map_add, map_add, lie_add, ih₁, ih₂]

private lemma descendingIdealStep_baseChange
    {E : Type*} [Field E] [Algebra k E] (A : Submodule k L) :
    descendingIdealStep (baseChangeSubmodule E A) =
      baseChangeSubmodule E (descendingIdealStep A) := by
  let b := Module.Basis.ofVectorSpace k E
  ext z
  rw [mem_baseChangeSubmodule_iff (descendingIdealStep A) b z]
  constructor
  · intro ⟨hzA, hzbr⟩ i
    refine ⟨(mem_baseChangeSubmodule_iff A b z).mp hzA i, fun y => ?_⟩
    have hmem := (mem_baseChangeSubmodule_iff A b ⁅(1 : E) ⊗ₜ[k] y, z⁆).mp
      (hzbr ((1 : E) ⊗ₜ[k] y)) i
    rwa [tensorCoord_lie_one_tmul] at hmem
  · intro hcoord
    refine ⟨(mem_baseChangeSubmodule_iff A b z).mpr (fun i => (hcoord i).1), fun w => ?_⟩
    rcases exists_finset_tensor_eq_sum_coord b z with ⟨s, _, hzsum⟩
    rw [hzsum, lie_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    induction w using TensorProduct.inductionOn with
    | tmul e y =>
      have hbr : ⁅e ⊗ₜ[k] y, (b i) ⊗ₜ[k] (tensorCoord b i z)⁆ =
          (e * b i) ⊗ₜ[k] ⁅y, tensorCoord b i z⁆ := by
        simp [LieAlgebra.ExtendScalars.bracket_tmul]
      rw [hbr]
      exact tmul_mem_baseChangeSubmodule A (e * b i) ((hcoord i).2 y)
    | add w₁ w₂ ih₁ ih₂ =>
      rw [add_lie]
      exact Submodule.add_mem _ ih₁ ih₂

private lemma descendingIdealChain_baseChange
    {E : Type*} [Field E] [Algebra k E] (A : Submodule k L) :
    ∀ n : ℕ, descendingIdealChain (baseChangeSubmodule E A) n =
      baseChangeSubmodule E (descendingIdealChain A n)
  | 0 => rfl
  | n + 1 => by
    change descendingIdealStep (descendingIdealChain (baseChangeSubmodule E A) n) =
      baseChangeSubmodule E (descendingIdealStep (descendingIdealChain A n))
    rw [descendingIdealChain_baseChange A n, descendingIdealStep_baseChange]

private lemma baseChangeSubmodule_bot (E : Type*) [Field E] [Algebra k E] :
    baseChangeSubmodule E (⊥ : Submodule k L) = ⊥ := by
  rw [baseChangeSubmodule, eq_bot_iff, Submodule.span_le]
  rintro _ ⟨⟨a, ha⟩, rfl⟩
  have ha0 : a = 0 := ha
  simp [ha0]

theorem descending_ideal_chain_captures_simple_factor_proof
    {E : Type*} [Field E] [Algebra k E]
    [Module.Finite k L] [LieAlgebra.IsSimple k L]
    (A : Submodule k L)
    (I_E : LieIdeal E (E ⊗[k] L))
    (hI_ne : I_E ≠ ⊥)
    (hI_le : (I_E : Submodule E (E ⊗[k] L)) ≤
      Submodule.span E (Set.range (fun a : A => (1 : E) ⊗ₜ[k] (a : L)))) :
    (∃ N : ℕ, descendingIdealChain A (N + 1) = descendingIdealChain A N ∧
      (I_E : Submodule E (E ⊗[k] L)) ≤
        Submodule.span E (Set.range (fun a : descendingIdealChain A N => (1 : E) ⊗ₜ[k] (a : L)))) ∧
    A = ⊤ := by
  have hstab : descendingIdealChain A (Module.finrank k L + 1) =
      descendingIdealChain A (Module.finrank k L) :=
    descendingIdealChain_stabilizes A
  have hI_chain : (I_E : Submodule E (E ⊗[k] L)) ≤
      baseChangeSubmodule E (descendingIdealChain A (Module.finrank k L)) := by
    rw [← descendingIdealChain_baseChange A (Module.finrank k L)]
    exact ideal_le_descendingIdealChain (baseChangeSubmodule E A) I_E hI_le (Module.finrank k L)
  refine ⟨⟨Module.finrank k L, hstab, hI_chain⟩, ?_⟩
  have hne : largestIdealIn A ≠ ⊥ := by
    intro hbot
    have hchain_bot : descendingIdealChain A (Module.finrank k L) = ⊥ :=
      congrArg LieSubmodule.toSubmodule hbot
    rw [hchain_bot, baseChangeSubmodule_bot] at hI_chain
    apply hI_ne
    ext x
    exact ⟨fun hx => hI_chain hx, fun hx => by
      have : x = 0 := hx
      rw [this]; exact I_E.zero_mem⟩
  have htop : largestIdealIn A = ⊤ :=
    (LieAlgebra.IsSimple.eq_bot_or_eq_top (R := k) (L := L) (largestIdealIn A)).resolve_left hne
  have hle : (⊤ : Submodule k L) ≤ A := by
    have hsub : (largestIdealIn A : Submodule k L) ≤ A :=
      descendingIdealChain_antitone A (Nat.zero_le (Module.finrank k L))
    rw [htop] at hsub
    exact hsub
  exact top_le_iff.mp hle

end DescendingIdealChain

end GeometricHodgeZP
