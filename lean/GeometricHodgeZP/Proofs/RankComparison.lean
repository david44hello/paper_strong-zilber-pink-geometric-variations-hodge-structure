-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.GeometricInterfaces
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace GeometricHodgeZP

open Matrix

/-- **Section 2.3 stacked-matrix rank increase**:
For linear maps `A : T →ₗ[k] W₁` and `P₀ : T →ₗ[k] W₂`, adjoining `P₀` increases the rank by
exactly `finrank k (P₀ (ker A))`. -/
theorem stacked_rank_increase
    {k T W₁ W₂ : Type*} [Field k]
    [AddCommGroup T] [Module k T] [Module.Finite k T]
    [AddCommGroup W₁] [Module k W₁]
    [AddCommGroup W₂] [Module k W₂]
    (A : T →ₗ[k] W₁) (P₀ : T →ₗ[k] W₂) :
    Module.finrank k (LinearMap.range (A.prod P₀)) =
      Module.finrank k (LinearMap.range A) +
      Module.finrank k (Submodule.map P₀ (LinearMap.ker A)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A
  have h2 := LinearMap.finrank_range_add_finrank_ker (A.prod P₀)
  let P_res : LinearMap.ker A →ₗ[k] W₂ := P₀.comp (LinearMap.ker A).subtype
  have h3 := LinearMap.finrank_range_add_finrank_ker P_res
  have hrange : LinearMap.range P_res = Submodule.map P₀ (LinearMap.ker A) := by
    ext w
    simp [P_res]
  have hker_iso : LinearMap.ker P_res ≃ₗ[k] LinearMap.ker (A.prod P₀) :=
    { toFun := fun x => ⟨x.1.1, by
        rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero]
        exact ⟨x.1.2, x.2⟩⟩
      invFun := fun x => ⟨⟨x.1, by
        have hx := x.2
        rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero] at hx
        exact hx.1⟩, by
        have hx := x.2
        rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero] at hx
        exact hx.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_eq : Module.finrank k (LinearMap.ker P_res) =
      Module.finrank k (LinearMap.ker (A.prod P₀)) := hker_iso.finrank_eq
  rw [hrange, hker_eq] at h3
  omega

/-- **Section 2.3 difference-map rank-nullity bound (uniform in `s ≥ 0`, including `s = 0`)**:
If `s` vectors in `ker Ω` have linearly independent images under `baseProj ∘ dπ`,
and `ker Ω ≤ ker (diff ∘ dπ)`, then `rank (diff ∘ dπ) + s ≤ rank dπ`. -/
theorem stacked_kernel_projection_rank_ge_proof
    {k T V W U B : Type*} [Field k]
    [AddCommGroup T] [Module k T] [Module.Finite k T]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    [AddCommGroup U] [Module k U] [Module.Finite k U]
    [AddCommGroup B] [Module k B]
    (Ω : T →ₗ[k] B) (dπ : T →ₗ[k] V) (diff : V →ₗ[k] W) (baseProj : V →ₗ[k] U)
    (hker : LinearMap.ker Ω ≤ LinearMap.ker (diff.comp dπ))
    (s : ℕ) (v : Fin s → T)
    (hvΩ : ∀ i, Ω (v i) = 0)
    (hind : LinearIndependent k (fun i => baseProj (dπ (v i)))) :
    Module.finrank k (LinearMap.range (diff.comp dπ)) + s ≤
      Module.finrank k (LinearMap.range dπ) := by
  let f : LinearMap.range dπ →ₗ[k] W := diff.comp (LinearMap.range dπ).subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange_eq : LinearMap.range f = LinearMap.range (diff.comp dπ) := by
    ext w
    simp only [f, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨dπ t, ⟨t, rfl⟩, rfl⟩
  let u : Fin s → LinearMap.ker f := fun i =>
    ⟨⟨dπ (v i), ⟨v i, rfl⟩⟩, by
      change diff (dπ (v i)) = 0
      have hv_mem : v i ∈ LinearMap.ker Ω := hvΩ i
      exact hker hv_mem⟩
  let proj : LinearMap.ker f →ₗ[k] U :=
    baseProj.comp ((LinearMap.range dπ).subtype.comp (LinearMap.ker f).subtype)
  have hu_li : LinearIndependent k u := by
    have hcomp : proj ∘ u = fun i => baseProj (dπ (v i)) := rfl
    have hli_comp : LinearIndependent k (proj ∘ u) := hcomp.symm ▸ hind
    exact LinearIndependent.of_comp proj hli_comp
  have hs_le : s ≤ Module.finrank k (LinearMap.ker f) := by
    have := hu_li.fintype_card_le_finrank
    simpa using this
  rw [hrange_eq] at hrn
  omega

/-- **Section 2.3 defect inequality** (`s ≥ 0`, including `s = 0`). -/
theorem rank_comparison_forces_e_le_proof (dZ dimZ dY dimY rPi : ℕ)
    (h1 : dY + dimZ ≤ rPi) (h2 : rPi ≤ dimY + dZ) :
    (dY : ℤ) - (dimY : ℤ) ≤ (dZ : ℤ) - (dimZ : ℤ) := by
  omega

section ResidueRankPreservation

private lemma exists_linearIndependent_subfamily
    {K n V : Type*} [Field K] [Fintype n] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (v : n → V) :
    ∃ idx : Fin (Module.finrank K (Submodule.span K (Set.range v))) → n,
      LinearIndependent K (v ∘ idx) := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range v)
  have hs_fin : s.Finite := (Set.finite_range v).subset hs_sub
  let s_fin : Finset V := hs_fin.toFinset
  have hs_coe : (s_fin : Set V) = s := hs_fin.coe_toFinset
  let incl : s_fin → s := fun x => ⟨(x : V), hs_coe ▸ x.2⟩
  have hincl : Function.Injective incl := fun x₁ x₂ h =>
    Subtype.ext (congrArg (Subtype.val : s → V) h)
  have hli_fin : LinearIndependent K (fun x : s_fin => (x : V)) :=
    LinearIndependent.comp hs_li incl hincl
  have hrange_eq : Set.range (fun x : s_fin => (x : V)) = s := by
    rw [Subtype.range_coe_subtype]
    exact hs_coe
  have hcard_s : Fintype.card s_fin = Module.finrank K (Submodule.span K (Set.range v)) := by
    have h1 := finrank_span_eq_card hli_fin
    rw [hrange_eq, hs_span] at h1
    exact h1.symm
  let e : Fin (Module.finrank K (Submodule.span K (Set.range v))) ≃ s_fin :=
    (Fintype.equivFinOfCardEq hcard_s).symm
  have hmem : ∀ j, (e j : V) ∈ Set.range v := fun j => hs_sub (hs_coe ▸ (e j).2)
  choose idx hidx using hmem
  refine ⟨idx, ?_⟩
  have hcomp : v ∘ idx = fun j => ((e j : s_fin) : V) := by
    ext j
    exact hidx j
  rw [hcomp]
  exact LinearIndependent.comp hli_fin e e.injective

/-- Over a field `K`, a matrix `A` of rank `r` has an `r × r` submatrix with nonzero determinant. -/
lemma exists_submatrix_det_ne_zero_of_rank
    {K m n : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) :
    ∃ (r_idx : Fin A.rank → m) (c_idx : Fin A.rank → n),
      (A.submatrix r_idx c_idx).det ≠ 0 := by
  classical
  obtain ⟨c₀, hc₀⟩ := exists_linearIndependent_subfamily (K := K) A.col
  have hcol_rk : Module.finrank K (Submodule.span K (Set.range A.col)) = A.rank :=
    A.rank_eq_finrank_span_cols.symm
  let c_idx : Fin A.rank → n := fun j => c₀ (Fin.cast hcol_rk.symm j)
  let B : Matrix m (Fin A.rank) K := A.submatrix id c_idx
  have hB_li : LinearIndependent K B.col := by
    have hcol_eq : B.col = (A.col ∘ c₀) ∘ Fin.cast hcol_rk.symm := by ext j i; rfl
    rw [hcol_eq]
    exact LinearIndependent.comp hc₀ (Fin.cast hcol_rk.symm) (Fin.cast_injective _)
  have hB_rank : B.rank = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    simpa using finrank_span_eq_card hB_li
  obtain ⟨r₀, hr₀⟩ := exists_linearIndependent_subfamily (K := K) Bᵀ.col
  have hrow_rk : Module.finrank K (Submodule.span K (Set.range Bᵀ.col)) = A.rank := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose, hB_rank]
  let r_idx : Fin A.rank → m := fun i => r₀ (Fin.cast hrow_rk.symm i)
  refine ⟨r_idx, c_idx, ?_⟩
  let C : Matrix (Fin A.rank) (Fin A.rank) K := A.submatrix r_idx c_idx
  have hCT_li : LinearIndependent K Cᵀ.col := by
    have hcol_eq : Cᵀ.col = (Bᵀ.col ∘ r₀) ∘ Fin.cast hrow_rk.symm := by ext i j; rfl
    rw [hcol_eq]
    exact LinearIndependent.comp hr₀ (Fin.cast hrow_rk.symm) (Fin.cast_injective _)
  have hCT_rank : Cᵀ.rank = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    simpa using finrank_span_eq_card hCT_li
  have hsurj : Function.Surjective Cᵀ.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hCT_rank)
  have hlin_surj : Function.Surjective Cᵀ.mulVecLin := hsurj
  have hlin_inj : Function.Injective Cᵀ.mulVecLin :=
    (LinearMap.injective_iff_surjective (f := Cᵀ.mulVecLin)).mpr hlin_surj
  let e := LinearEquiv.ofBijective Cᵀ.mulVecLin ⟨hlin_inj, hlin_surj⟩
  let D : Matrix (Fin A.rank) (Fin A.rank) K := LinearMap.toMatrix' e.symm.toLinearMap
  have hmul : Cᵀ * D = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    have hD : Matrix.toLin' D = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
    rw [LinearMap.comp_apply, hD, LinearMap.id_apply]
    exact e.apply_symm_apply v
  have hdet_mul : Cᵀ.det * D.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  intro hdet0
  have hCT_det0 : Cᵀ.det = 0 := by rwa [Matrix.det_transpose]
  rw [hCT_det0, zero_mul] at hdet_mul
  exact zero_ne_one hdet_mul

/-- **Section 2.3 residue-field rank preservation under gap**:
If every nonzero square minor of `M : Matrix m n R` maps to a nonzero element under `π : R →+* κ`,
then `rank_K (M.map ι) = rank_κ (M.map π)`. -/
theorem residue_rank_eq_of_gap
    {R K κ m n : Type*} [CommRing R] [IsDomain R] [Field K] [Field κ]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ι : R →+* K) (hι : Function.Injective ι)
    (π : R →+* κ)
    (M : Matrix m n R)
    (hgap : ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n),
      (M.submatrix r c).det ≠ 0 → π (M.submatrix r c).det ≠ 0) :
    (M.map ι).rank = (M.map π).rank := by
  apply le_antisymm
  · obtain ⟨r_idx, c_idx, hdetK⟩ := exists_submatrix_det_ne_zero_of_rank (M.map ι)
    have hdetR : (M.submatrix r_idx c_idx).det ≠ 0 := by
      intro h0
      apply hdetK
      have hmap : ((M.map ι).submatrix r_idx c_idx).det = ι (M.submatrix r_idx c_idx).det := by
        change ((M.submatrix r_idx c_idx).map ι).det = ι (M.submatrix r_idx c_idx).det
        exact (RingHom.map_det ι (M.submatrix r_idx c_idx)).symm
      rw [hmap, h0, map_zero]
    have hdetκ : ((M.map π).submatrix r_idx c_idx).det ≠ 0 := by
      have hmap : ((M.map π).submatrix r_idx c_idx).det = π (M.submatrix r_idx c_idx).det := by
        change ((M.submatrix r_idx c_idx).map π).det = π (M.submatrix r_idx c_idx).det
        exact (RingHom.map_det π (M.submatrix r_idx c_idx)).symm
      rw [hmap]
      exact hgap _ r_idx c_idx hdetR
    have hrk : ((M.map π).submatrix r_idx c_idx).rank = (M.map ι).rank := by
      simpa using Matrix.rank_of_det_ne_zero hdetκ
    have hle := Matrix.rank_submatrix_le (M.map π) r_idx c_idx
    omega
  · obtain ⟨r_idx, c_idx, hdetκ⟩ := exists_submatrix_det_ne_zero_of_rank (M.map π)
    have hdetR : (M.submatrix r_idx c_idx).det ≠ 0 := by
      intro h0
      apply hdetκ
      have hmap : ((M.map π).submatrix r_idx c_idx).det = π (M.submatrix r_idx c_idx).det := by
        change ((M.submatrix r_idx c_idx).map π).det = π (M.submatrix r_idx c_idx).det
        exact (RingHom.map_det π (M.submatrix r_idx c_idx)).symm
      rw [hmap, h0, map_zero]
    have hdetK : ((M.map ι).submatrix r_idx c_idx).det ≠ 0 := by
      have hmap : ((M.map ι).submatrix r_idx c_idx).det = ι (M.submatrix r_idx c_idx).det := by
        change ((M.submatrix r_idx c_idx).map ι).det = ι (M.submatrix r_idx c_idx).det
        exact (RingHom.map_det ι (M.submatrix r_idx c_idx)).symm
      rw [hmap]
      intro h0
      exact hdetR (hι (by simpa using h0))
    have hrk : ((M.map ι).submatrix r_idx c_idx).rank = (M.map π).rank := by
      simpa using Matrix.rank_of_det_ne_zero hdetK
    have hle := Matrix.rank_submatrix_le (M.map ι) r_idx c_idx
    omega

private lemma stackRows_map {m₁ m₂ n R S : Type*} (f : R → S)
    (A : Matrix m₁ n R) (B : Matrix m₂ n R) :
    (stackRows A B).map f = stackRows (A.map f) (B.map f) := by
  ext i j
  cases i <;> rfl

private lemma stackRows_mulVec_eq_zero_iff {m₁ m₂ n F : Type*} [Semiring F] [Fintype n]
    (A : Matrix m₁ n F) (B : Matrix m₂ n F) (v : n → F) :
    (stackRows A B).mulVec v = 0 ↔ A.mulVec v = 0 ∧ B.mulVec v = 0 := by
  constructor
  · intro h
    constructor
    · ext i
      exact congrFun h (Sum.inl i)
    · ext i
      exact congrFun h (Sum.inr i)
  · rintro ⟨hA, hB⟩
    ext i
    cases i with
    | inl i => exact congrFun hA i
    | inr i => exact congrFun hB i

private lemma rank_stackRows_eq_finrank_range_prod
    {F m₁ m₂ n : Type*} [Field F] [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n F) (B : Matrix m₂ n F) :
    (stackRows A B).rank = Module.finrank F (LinearMap.range (A.mulVecLin.prod B.mulVecLin)) := by
  let hsum_equiv : (m₁ ⊕ m₂ → F) ≃ₗ[F] (m₁ → F) × (m₂ → F) :=
    { toFun := fun f => (fun i => f (Sum.inl i), fun j => f (Sum.inr j))
      invFun := fun p => Sum.elim p.1 p.2
      left_inv := fun f => by ext x; cases x <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcomp : hsum_equiv.toLinearMap.comp (stackRows A B).mulVecLin =
      A.mulVecLin.prod B.mulVecLin := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · ext i; rfl
    · ext j; rfl
  change Module.finrank F (LinearMap.range (stackRows A B).mulVecLin) = _
  rw [← hcomp]
  have hr : LinearMap.range (hsum_equiv.toLinearMap.comp (stackRows A B).mulVecLin) =
      Submodule.map hsum_equiv.toLinearMap (LinearMap.range (stackRows A B).mulVecLin) :=
    LinearMap.range_comp _ _
  rw [hr]
  let S_r := LinearMap.range (stackRows A B).mulVecLin
  have heq : LinearMap.range (hsum_equiv.toLinearMap.comp S_r.subtype) =
      Submodule.map hsum_equiv.toLinearMap S_r := by
    ext y
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  exact ((LinearEquiv.ofInjective (hsum_equiv.toLinearMap.comp S_r.subtype)
      (hsum_equiv.injective.comp Subtype.val_injective)).trans
    (LinearEquiv.ofEq _ _ heq)).finrank_eq

/-- **Section 2.3 residue-to-characteristic-zero lifting under gap**:
wires `residue_rank_eq_of_gap` and `stacked_rank_increase` directly to lift `s` vectors in
`ker [J_κ; Ω_κ]` with `P_0`-independent images over `κ` to `s` vectors in
`ker J_K ∩ ker Ω_K` with `P_0`-independent images over `K` (valid for all `s ≥ 0`). -/
theorem residue_lift_sample_vecs_of_gap_proof
    {R K κ mJ mΩ mP n : Type*} [CommRing R] [IsDomain R] [Field K] [Field κ]
    [Fintype mJ] [DecidableEq mJ] [Fintype mΩ] [DecidableEq mΩ]
    [Fintype mP] [DecidableEq mP] [Fintype n] [DecidableEq n]
    (ι : R →+* K) (hι : Function.Injective ι) (π : R →+* κ)
    (J : Matrix mJ n R) (Ω_mat : Matrix mΩ n R) (P0_mat : Matrix mP n R)
    (hgapA : ∀ (k : ℕ) (r : Fin k → mJ ⊕ mΩ) (c : Fin k → n),
      ((stackRows J Ω_mat).submatrix r c).det ≠ 0 →
        π ((stackRows J Ω_mat).submatrix r c).det ≠ 0)
    (hgapB : ∀ (k : ℕ) (r : Fin k → (mJ ⊕ mΩ) ⊕ mP) (c : Fin k → n),
      ((stackRows (stackRows J Ω_mat) P0_mat).submatrix r c).det ≠ 0 →
        π ((stackRows (stackRows J Ω_mat) P0_mat).submatrix r c).det ≠ 0)
    (s : ℕ) (vbar : Fin s → (n → κ))
    (hvJ : ∀ i, (J.map π).mulVec (vbar i) = 0)
    (hvΩ : ∀ i, (Ω_mat.map π).mulVec (vbar i) = 0)
    (hind : LinearIndependent κ (fun i => (P0_mat.map π).mulVec (vbar i))) :
    ∃ v : Fin s → LinearMap.ker (J.map ι).mulVecLin,
      (∀ i, (Ω_mat.map ι).mulVec (v i).1 = 0) ∧
      LinearIndependent K (fun i => (P0_mat.map ι).mulVec (v i).1) := by
  let A : Matrix (mJ ⊕ mΩ) n R := stackRows J Ω_mat
  let B : Matrix ((mJ ⊕ mΩ) ⊕ mP) n R := stackRows A P0_mat
  -- Step 1: Lower bound over residue field `κ` via `stacked_rank_increase`.
  have hker_vbar : ∀ i, vbar i ∈ LinearMap.ker (A.map π).mulVecLin := by
    intro i
    rw [LinearMap.mem_ker]
    change (A.map π).mulVec (vbar i) = 0
    rw [stackRows_map, stackRows_mulVec_eq_zero_iff]
    exact ⟨hvJ i, hvΩ i⟩
  let S_κ : Submodule κ (mP → κ) :=
    Submodule.map (P0_mat.map π).mulVecLin (LinearMap.ker (A.map π).mulVecLin)
  let w_κ : Fin s → S_κ := fun i =>
    ⟨(P0_mat.map π).mulVec (vbar i), ⟨vbar i, hker_vbar i, rfl⟩⟩
  have hw_κ_li : LinearIndependent κ w_κ :=
    LinearIndependent.of_comp S_κ.subtype hind
  have hs_le_κ : s ≤ Module.finrank κ S_κ := by
    simpa using hw_κ_li.fintype_card_le_finrank
  have hinc_κ : (B.map π).rank = (A.map π).rank + Module.finrank κ S_κ := by
    have h1 : (B.map π).rank =
        Module.finrank κ (LinearMap.range ((A.map π).mulVecLin.prod (P0_mat.map π).mulVecLin)) := by
      dsimp only [B]
      rw [stackRows_map]
      exact rank_stackRows_eq_finrank_range_prod (A.map π) (P0_mat.map π)
    rw [h1]
    exact stacked_rank_increase (A.map π).mulVecLin (P0_mat.map π).mulVecLin
  -- Step 2: Transfer both stacked ranks from `κ` to `K` via `residue_rank_eq_of_gap`.
  have hrkA : (A.map ι).rank = (A.map π).rank :=
    residue_rank_eq_of_gap ι hι π A hgapA
  have hrkB : (B.map ι).rank = (B.map π).rank :=
    residue_rank_eq_of_gap ι hι π B hgapB
  -- Step 3: Recover `s ≤ finrank K (P0_K (ker [J_K; Ω_K]))` via `stacked_rank_increase`.
  let S_K : Submodule K (mP → K) :=
    Submodule.map (P0_mat.map ι).mulVecLin (LinearMap.ker (A.map ι).mulVecLin)
  have hinc_K : (B.map ι).rank = (A.map ι).rank + Module.finrank K S_K := by
    have h1 : (B.map ι).rank =
        Module.finrank K (LinearMap.range ((A.map ι).mulVecLin.prod (P0_mat.map ι).mulVecLin)) := by
      dsimp only [B]
      rw [stackRows_map]
      exact rank_stackRows_eq_finrank_range_prod (A.map ι) (P0_mat.map ι)
    rw [h1]
    exact stacked_rank_increase (A.map ι).mulVecLin (P0_mat.map ι).mulVecLin
  have hs_le_K : s ≤ Module.finrank K S_K := by omega
  -- Step 4: Choose `s` basis vectors in `S_K` and lift preimages in `ker J_K ∩ ker Ω_K`.
  let b := Module.finBasis K S_K
  have hex : ∀ i : Fin s, ∃ u : n → K,
      u ∈ LinearMap.ker (A.map ι).mulVecLin ∧
      (P0_mat.map ι).mulVec u = (b (Fin.castLE hs_le_K i) : mP → K) := by
    intro i
    rcases (b (Fin.castLE hs_le_K i)).2 with ⟨u, hu, hPu⟩
    exact ⟨u, hu, hPu⟩
  choose u hu_ker hu_P0 using hex
  have hu_JΩ : ∀ i, (J.map ι).mulVec (u i) = 0 ∧ (Ω_mat.map ι).mulVec (u i) = 0 := by
    intro i
    have hA0 : (A.map ι).mulVec (u i) = 0 := hu_ker i
    rw [stackRows_map, stackRows_mulVec_eq_zero_iff] at hA0
    exact hA0
  refine ⟨fun i => ⟨u i, (hu_JΩ i).1⟩, fun i => (hu_JΩ i).2, ?_⟩
  have hcomp : (fun i => (P0_mat.map ι).mulVec (u i)) =
      S_K.subtype ∘ (fun i => b (Fin.castLE hs_le_K i)) := by
    ext i j
    exact congrFun (hu_P0 i) j
  rw [hcomp]
  have hli_sub : LinearIndependent K (fun i => b (Fin.castLE hs_le_K i)) :=
    b.linearIndependent.comp (Fin.castLE hs_le_K) (Fin.castLE_injective hs_le_K)
  exact hli_sub.map' S_K.subtype (Submodule.ker_subtype S_K)

end ResidueRankPreservation

end GeometricHodgeZP
