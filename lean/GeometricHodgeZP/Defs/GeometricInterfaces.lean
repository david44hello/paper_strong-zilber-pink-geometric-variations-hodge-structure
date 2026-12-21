-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.DefectAndOptima
public import GeometricHodgeZP.Defs.LieAlgebraCore
public import GeometricHodgeZP.Defs.HodgeProjection
public import GeometricHodgeZP.Defs.HorizontalODE
public import GeometricHodgeZP.Defs.PathGeometric
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Countable
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace GeometricHodgeZP

open scoped BigOperators TensorProduct

/-- Vertical stacking of two matrices with the same column index type. -/
def stackRows {m₁ m₂ n R : Type*} (A : Matrix m₁ n R) (B : Matrix m₂ n R) :
    Matrix (m₁ ⊕ m₂) n R :=
  Matrix.of (Sum.elim A B)

/-- A closed algebraic subset `B ⊆ S`, represented by its downward-closed family of closed
irreducible subvarieties together with its finite list of irreducible components. -/
structure ClosedAlgSubset (S : SubvarSpace) where
  /-- Membership of closed irreducible subvarieties in `B`. -/
  mem : Set S.Subvar
  /-- Finite set of irreducible components of `B`. -/
  components : Finset S.Subvar
  mem_isClosed : ∀ {Z}, Z ∈ mem → S.isClosed Z
  mem_downward : ∀ {Z W}, W ∈ mem → S.isClosed Z → S.le Z W → Z ∈ mem
  comp_mem : ∀ Y ∈ components, Y ∈ mem
  mem_covered : ∀ {Z}, Z ∈ mem → ∃ Y ∈ components, S.le Z Y

/-- Explicit Section 2.1 inputs for countability and `Q̄`-descent of `e`-optima on a general
(possibly empty or reducible) locally closed input `X ⊂ S` over `Q̄`.

External mathematical inputs recorded explicitly as fields:
- Cattani--Deligne--Kaplan (1995, Theorem 1.1) + OpenAI (Lemma 6.1): every irreducible
  `Z ∈ X.relClosed` lifts to an irreducible component `W` of a bounded-norm integral Hodge
  locus (from countably many finite families) where the detecting tuple of `M_Z` stays flat,
  forcing `d(W) ≤ d(Z)`; equality `d(W) = d(Z)` is PROVED in Lean via monotonicity `d_mono`.
- Goel (2026, Hexagon 2612.01812v2, Theorem 1.2): `Aut(ℂ/Q̄)`-transport of rational Hodge
  tensors preserves pointwise `d({z})`, combined with `d(Z) = max_{z ∈ Z(ℂ)} d({z})`
  (OpenAI Lemmas 6.1--6.2) and Chow-point algebraicity from countable orbits. -/
structure DescentInput (S : SubvarSpace) (X : LocalClosedInput S) where
  /-- Predicate that a subvariety of `X_ℂ` descends to `Q̄`. -/
  DefinedOverQbar : S.Subvar → Prop
  /-- Countable index set of polarizable weight-zero tensor constructions and norm bounds
  (CDK 1995 Theorem 1.1). -/
  CdkIndex : Type
  [cdkCountable : Countable CdkIndex]
  /-- Finite set of irreducible closed images in `X_ℂ` for each CDK index. -/
  cdkFamily : CdkIndex → Finset S.Subvar
  /-- CDK Theorem 1.1 + OpenAI Lemma 6.1 detecting tuple: every irreducible `Z ∈ X.relClosed`
  lifts to a component `W` of a bounded-norm Hodge locus where the detecting Hodge tuple of
  `M_Z` remains flat, giving `M_W ⊆ M_Z` and hence `d(W) ≤ d(Z)` (`d(W) = d(Z)` is proved in
  Lean from `Z ⊆ W` and `S.d_mono`). -/
  cdk_lift : ∀ Z, Z ∈ X.relClosed →
    ∃ idx : CdkIndex, ∃ W ∈ cdkFamily idx, W ∈ X.relClosed ∧ S.le Z W ∧ S.d W ≤ S.d Z
  /-- Field automorphism group `Aut(ℂ/Q̄)` acting on complex points and subvarieties of `X_ℂ`. -/
  Galois : Type
  [galGroup : Group Galois]
  galAct : Galois → S.Subvar → S.Subvar
  gal_preserves_relClosed : ∀ σ Z, Z ∈ X.relClosed → galAct σ Z ∈ X.relClosed
  gal_preserves_le : ∀ σ Z W, S.le Z W → S.le (galAct σ Z) (galAct σ W)
  gal_inv : ∀ σ Z, galAct σ⁻¹ (galAct σ Z) = Z
  gal_preserves_dim : ∀ σ Z, S.dim (galAct σ Z) = S.dim Z
  /-- Complex points of `S` and pointwise flag-orbit dimension `d({z})`, with
  `d(Z) = max_{z ∈ Z(ℂ)} d({z})` (OpenAI Lemmas 6.1--6.2) and `Aut(ℂ/Q̄)`-invariance of
  `d({z})` from Goel (2026, Theorem 1.2) rational Hodge tensor transport. -/
  Pt : Type
  memPt : Pt → S.Subvar → Prop
  dPt : Pt → ℕ
  galPt : Galois → Pt → Pt
  galPt_mem : ∀ σ z Z, memPt z Z ↔ memPt (galPt σ z) (galAct σ Z)
  galPt_dPt : ∀ σ z, dPt (galPt σ z) = dPt z
  d_ge_dPt : ∀ Z z, memPt z Z → dPt z ≤ S.d Z
  d_attained : ∀ Z, ∃ z, memPt z Z ∧ dPt z = S.d Z
  /-- Countable `Aut(ℂ/Q̄)`-orbit of the projective closure forces Chow-point algebraicity
  over `Q̄` (Section 2.1). -/
  definedOverQbar_of_countable_orbit :
    ∀ Z, (Set.range (fun σ : Galois => galAct σ Z)).Countable → DefinedOverQbar Z

attribute [instance] DescentInput.cdkCountable DescentInput.galGroup

/-- Cited OpenAI sampling, gap-lift, and low-locus comparison inputs for an eligible internal
subvariety `Z_int ∈ X_int.relClosed` in Section 2.3 (OpenAI Dec 11, 2026 preprint:
Theorem 7.6(ii) & (7.3), Lemmas 6.1--6.3, 7.2--7.5, 8.2--8.3, §8.2 p. 37 proof of
Proposition 8.1, Proposition 10.1, Lemmas 10.2--10.3, Theorem 10.4; Hamm--Lê 1985
Theorem 1.1.3(ii)).

Applies specifically to an eligible internal algebraic input `Z_int` on the path-geometric
level-4 presentation (`cohomData.IsPathGeomLevel`, proved in Section 2.2) equipped with its
marked smooth point `b` of complexity `≤ B^{O(1)}`, unbounded scale `u = max(B, H)`, and
precision `g` (`EligibleInternal Z_int`).

Explicitly records the cited OpenAI outputs at the common smooth gap point `q` of `T`
(`T_q T = ker J_K`) and its low base closure `Y_int ⊇ Z_int`:
- moderate-ring matrices `(J, Ω_mat, P0_mat)` over `R` satisfying the gap minor condition;
- residue-field sample derivatives `vbar` over `κ` (OpenAI Lemmas 8.2--8.3 & horizontality);
- tangent map `dπ_q`, difference map `diff` on the full `T_q T`, with `ker Ω_q ⊆ ker(diff ∘ dπ_q)`
  (differentiation of `σ⁻¹ F_dR`), `rank(diff ∘ dπ_q) = d(Y_int)` (OpenAI Thm 7.6(ii) (7.3)
  + Lem 6.2), and `rank(dπ_q) ≤ dim Y_int + d(Z_int)` (OpenAI §8.2 p. 37 Prop 8.1 +
  Lemmas 6.2 & 7.2 persistence of low flag-orbit equations of `M_Z` from `p` to `q` onto `T`
  + generic rank in char 0 at smooth `q`).

From these cited inputs, Lean PROVES:
1. characteristic-zero lifting of `s = dim Z_int` vectors in `ker J_K ∩ ker Ω_K` with
   linearly independent `P_0`-images (`residue_lift_sample_vecs_of_gap`, wiring
   `residue_rank_eq_of_gap` + `stacked_rank_increase`);
2. `d(Y_int) + dim Z_int ≤ rank(dπ_q) ≤ dim Y_int + d(Z_int)` (`stacked_kernel_projection_rank_ge`);
3. `e(Y_int) ≤ e(Z_int)` (`rank_comparison_forces_e_le`), forcing `Y_int = Z_int` and
   `IsLow Z_int` when `Z_int` is `e`-optimal. -/
structure OpenAIGapData (S_int : SubvarSpace) (X_int : LocalClosedInput S_int)
    (IsLow : S_int.Subvar → Prop) (Z_int : S_int.Subvar) where
  /-- Irreducible low enlargement `Y_int ⊇ Z_int` in `X_int` (from the gap lift `q` of
  OpenAI Theorem 7.6(ii), exact low locus of `x` in Lemmas 7.3 & 7.5, and §8.2 Prop 8.1). -/
  Y_int : S_int.Subvar
  Y_int_rc : Y_int ∈ X_int.relClosed
  Z_le_Y : S_int.le Z_int Y_int
  Y_int_low : IsLow Y_int
  /-- Ring `R` of moderate numbers (integral domain), characteristic-zero field `K`,
  and residue field `κ` (OpenAI Sections 7.4--7.5). -/
  R : Type
  [RCommRing : CommRing R]
  [RDomain : IsDomain R]
  K : Type
  [KField : Field K]
  ι : R →+* K
  ι_inj : Function.Injective ι
  κ : Type
  [κField : Field κ]
  π : R →+* κ
  /-- Finite coordinate index types for the Jacobian `J` of low equations cutting out `T` at
  smooth `q`, connection `Ω_q`, base projection `P_0`, and ambient tangent space. -/
  mJ : Type
  [mJFin : Fintype mJ]
  [mJDec : DecidableEq mJ]
  mΩ : Type
  [mΩFin : Fintype mΩ]
  [mΩDec : DecidableEq mΩ]
  mP : Type
  [mPFin : Fintype mP]
  [mPDec : DecidableEq mP]
  n : Type
  [nFin : Fintype n]
  [nDec : DecidableEq n]
  /-- Moderate-ring matrices `J`, `Ω_q`, and `P_0` evaluated at `q` (low rational functions
  with unit denominators at `q`). -/
  J : Matrix mJ n R
  Ω_mat : Matrix mΩ n R
  P0_mat : Matrix mP n R
  /-- Gap condition at `q` (OpenAI Sections 7.4--7.5 & Theorem 7.6(ii)): every nonzero square
  minor of `[J; Ω_q]` and `[J; Ω_q; P_0]` is a unit (maps to a nonzero element in `κ`). -/
  gap_JΩ : ∀ (k : ℕ) (r : Fin k → mJ ⊕ mΩ) (c : Fin k → n),
    ((stackRows J Ω_mat).submatrix r c).det ≠ 0 →
      π ((stackRows J Ω_mat).submatrix r c).det ≠ 0
  gap_JΩP0 : ∀ (k : ℕ) (r : Fin k → (mJ ⊕ mΩ) ⊕ mP) (c : Fin k → n),
    ((stackRows (stackRows J Ω_mat) P0_mat).submatrix r c).det ≠ 0 →
      π ((stackRows (stackRows J Ω_mat) P0_mat).submatrix r c).det ≠ 0
  /-- Residue-field sample vectors `vbar_i` (`0 ≤ i < dim Z_int`) from OpenAI Lemmas 8.2--8.3
  and horizontality `Ω_p(v_i) = 0` with `q̄ = p̄`: killed by `J̄` and `Ω̄_q`, with linearly
  independent base projections `P̄_0(vbar_i)` over `κ` (vacuous when `dim Z_int = 0`). -/
  vbar : Fin (S_int.dim Z_int) → (n → κ)
  vbar_ker_J : ∀ i, (J.map π).mulVec (vbar i) = 0
  vbar_ker_Ω : ∀ i, (Ω_mat.map π).mulVec (vbar i) = 0
  vbar_P0_indep : LinearIndependent κ (fun i => (P0_mat.map π).mulVec (vbar i))
  /-- Characteristic-zero tangent-space maps at smooth `q` on the FULL tangent space
  `T_q T = ker (J_K)`: `dπ_q`, difference map `diff : (ξ, ζ) ↦ dF_y(ξ) - ζ`, and base
  projection `baseProj`. -/
  V : Type
  [VAdd : AddCommGroup V]
  [VMod : Module K V]
  [VFin : Module.Finite K V]
  W : Type
  [WAdd : AddCommGroup W]
  [WMod : Module K W]
  [WFin : Module.Finite K W]
  dπ_q : LinearMap.ker (J.map ι).mulVecLin →ₗ[K] V
  diff : V →ₗ[K] W
  baseProj : V →ₗ[K] (mP → K)
  /-- Compatibility of `baseProj ∘ dπ_q` with `P_0` on `T_q T`. -/
  baseProj_comp_dπ : ∀ t : LinearMap.ker (J.map ι).mulVecLin,
    baseProj (dπ_q t) = (P0_mat.map ι).mulVec t.1
  /-- Differentiation of `σ⁻¹ F_dR` (OpenAI §8.2 p. 37 Prop 8.1):
  `ker (Ω_q|_{T_q T}) ⊆ ker (diff ∘ dπ_q)`. -/
  ker_Ω_le : ∀ t : LinearMap.ker (J.map ι).mulVecLin,
    (Ω_mat.map ι).mulVec t.1 = 0 → diff (dπ_q t) = 0
  /-- OpenAI Theorem 7.6(ii), (7.3) + Lemma 6.2 + §8.2 Prop 8.1: on the full `T_q T`,
  `rank (diff ∘ dπ_q) = d(Y_int)`. -/
  diff_rank_eq_dY : Module.finrank K (LinearMap.range (diff.comp dπ_q)) = S_int.d Y_int
  /-- OpenAI §8.2 p. 37 Prop 8.1 + Lemmas 6.2 & 7.2 + generic rank in char 0 at smooth `q`:
  low flag-orbit equations of `M_Z` vanish at `p`, hence at `q` by gap and on `T`, giving
  `rank(dπ_q) ≤ dim π(T) ≤ dim Y_int + d(Z_int)`. -/
  dπ_rank_le : Module.finrank K (LinearMap.range dπ_q) ≤ S_int.dim Y_int + S_int.d Z_int

attribute [instance]
  OpenAIGapData.RCommRing OpenAIGapData.RDomain
  OpenAIGapData.KField OpenAIGapData.κField
  OpenAIGapData.mJFin OpenAIGapData.mJDec
  OpenAIGapData.mΩFin OpenAIGapData.mΩDec
  OpenAIGapData.mPFin OpenAIGapData.mPDec
  OpenAIGapData.nFin OpenAIGapData.nDec
  OpenAIGapData.VAdd OpenAIGapData.VMod OpenAIGapData.VFin
  OpenAIGapData.WAdd OpenAIGapData.WMod OpenAIGapData.WFin

/-- Explicit inputs for Proposition 2.1 (Section 2): finiteness and `Q̄`-descent of `e`-optima
on a general (possibly empty or reducible) locally closed input `X ⊂ S` over `Q̄` for a direct
sum of geometric cohomology variations over `Q̄`.

Separates:
1. Section 2.1 `DescentInput` on both `S` and its connected finite étale level-4 cover `S_level`;
2. Section 2.2 smooth-projective cohomology presentation (`SmoothProjCohomologyData`, proving
   `cohomData.IsPathGeomLevel` via `path_geometric_of_smooth_proj_cohomology` from Hamm--Lê
   1985 Theorem 1.1.3(ii), affine replacement, OpenAI Definition 6.7 / Proposition 10.1 /
   Lemmas 6.3 & 10.2 / Theorem 10.4, and OpenAI *Monodromy* §8.1 pp. 42--45 Lemma 8.1);
3. Section 2.3 Northcott + ultrapower (`OpenAI §7.1`) producing an eligible internal
   `e`-optimum (`EligibleInternal Z_int`: marked smooth point `b`, unbounded scale `u = max(B, H)`,
   precision `g`) to which `OpenAIGapData` and OpenAI Theorem 7.6(i) apply. -/
structure ArithmeticInput (S : SubvarSpace) (X : LocalClosedInput S) where
  /-- Section 2.1 descent input (CDK Theorem 1.1 + Goel Theorem 1.2 + Chow) on `S`. -/
  baseDescent : DescentInput S X
  /-- Connected finite étale level-4 cover over `Q̄` (OpenAI Lemma 6.3, Sections 2.2--2.3),
  carrying the exact same Section 2.1 descent input on `X_level`. -/
  S_level : SubvarSpace
  X_level : LocalClosedInput S_level
  levelDescent : DescentInput S_level X_level
  push : S_level.Subvar → S.Subvar
  lift_exists : ∀ Z, Z ∈ X.relClosed →
    ∃ Z', Z' ∈ X_level.relClosed ∧ push Z' = Z ∧
      S_level.dim Z' = S.dim Z ∧ S_level.d Z' = S.d Z
  push_relClosed : ∀ {W'}, W' ∈ X_level.relClosed → push W' ∈ X.relClosed
  push_mono : ∀ {Z' W'}, Z' ∈ X_level.relClosed → W' ∈ X_level.relClosed →
    S_level.le Z' W' → S.le (push Z') (push W')
  push_dim : ∀ {Z'}, Z' ∈ X_level.relClosed → S_level.dim Z' = S.dim (push Z')
  push_d : ∀ {Z'}, Z' ∈ X_level.relClosed → S_level.d Z' = S.d (push Z')
  /-- Section 2.2 smooth-projective cohomology presentation data on `S` and `S_level`
  (Hamm--Lê 1985 Theorem 1.1.3(ii), affine replacement, OpenAI Definition 6.7,
  Proposition 10.1, Lemmas 6.3 & 10.2, Theorem 10.4): `cohomData.IsPathGeomLevel` is
  PROVED in Lean for arbitrary degrees `k` via `path_geometric_of_smooth_proj_cohomology`. -/
  cohomData : SmoothProjCohomologyData
  /-- Section 2.3 ultrapower environment on the level cover (OpenAI §7.1 + Northcott):
  `EligibleInternal Z_int` records that `Z_int` is an internal algebraic subvariety with its
  marked smooth point `b` of complexity `≤ B^{O(1)}`, unbounded scale `u = max(B, H)`, and
  precision `g` (setting U of OpenAI §7.1). -/
  S_int : SubvarSpace
  X_int : LocalClosedInput S_int
  EligibleInternal : S_int.Subvar → Prop
  IsLow : S_int.Subvar → Prop
  B_low : S_int.Subvar → Prop
  H_low : S_int.Subvar → Prop
  /-- Northcott + countably saturated ultrapower (`OpenAI §7.1` & `§8.1`): an infinite family
  of `Q̄`-optima on `X_level` yields an internal `e`-optimum `Z_int` with marked smooth point
  `b` and unbounded complexity `u = max(B, H)`. -/
  unbounded_optimizer_of_infinite :
    (S_level.eOptimaIn X_level).Infinite →
    (∀ Z', S_level.IsEOptimalIn X_level Z' → levelDescent.DefinedOverQbar Z') →
    ∃ Z_int : S_int.Subvar,
      S_int.IsEOptimalIn X_int Z_int ∧ EligibleInternal Z_int ∧ ¬ (B_low Z_int ∧ H_low Z_int)
  /-- OpenAI Theorem 7.6(ii), Lemmas 8.2--8.3, and §8.2 Prop 8.1 apply under the proved
  Section 2.2 `cohomData.IsPathGeomLevel` to any eligible internal subvariety
  `Z_int ∈ X_int.relClosed` (no optimality premise). -/
  openai_sampling_and_gap_lift :
    cohomData.IsPathGeomLevel →
    ∀ Z_int : S_int.Subvar, Z_int ∈ X_int.relClosed → EligibleInternal Z_int →
      Nonempty (OpenAIGapData S_int X_int IsLow Z_int)
  /-- Low complexity implies `B ≤ u^{o(1)}` (Chow/closure bounds). -/
  low_implies_B_low : ∀ Z_int : S_int.Subvar, EligibleInternal Z_int → IsLow Z_int → B_low Z_int
  /-- OpenAI Theorem 7.6(i) applied under `cohomData.IsPathGeomLevel` in the same original
  marking at `b` to low `Z_int` implies `H ≤ u^{o(1)}`. -/
  low_implies_H_low : cohomData.IsPathGeomLevel →
    ∀ Z_int : S_int.Subvar, EligibleInternal Z_int → IsLow Z_int → H_low Z_int

/-- Explicit inputs for Lemma 3.1 (Section 3.1, "One section for a whole fiber"):
a quasi-projective parameter space `B` of dimension `t` with constant variation (allowing
positive `d(P_0) ≤ d(T_0)`), a relatively closed family `Y ⊂ B × S`, a possibly empty or
reducible complex fiber `Y_b`, and repeated fiber products `R_0, ..., R_{t+1}` with general
closed container `R_last_input`.

Contains ONLY genuine algebraic-geometry and Hodge-filtration primitives:
- Segre projection and hyperplane-section degree bound;
- finite-list scoped jointly very general point choice (`∀ G : Finset S.Subvar, ... →
  ∃ stepPt ...`, avoiding any global diagonal clash across unchosen subvarieties);
- existence of a fiber component `W` of `T_{i+1}(z)` containing `U` satisfying the standard
  Fiber Dimension Theorem `dim T_{i+1} ≤ dim T_i + dim W`;
- Deligne strictness + OpenAI Lemma 6.2 (`HodgeStrictProjData`) for the prefix projection
  `R_{i+1} → R_i` and last-coordinate projection `R_{i+1} → S`.

Both `d({b_i} × Z_i) = d(P_{i+1})` and the double projection-increment inequality
`Δ_i(T) - Δ_i(P) ≥ d({b_i} × W) - d({b_i} × Z_i) ≥ d(W) - d(Z_i)` are PROVED in Lean. -/
structure IncidenceFamily (S : SubvarSpace) (t : ℕ) (R : Fin (t + 2) → SubvarSpace)
    (R_last_input : LocalClosedInput (R (Fin.last (t + 1)))) where
  /-- The complex fiber `Y_b ⊆ S` (possibly empty or reducible). -/
  Yb : LocalClosedInput S
  /-- Every subvariety of `R 0 = B` has dimension at most `t`. -/
  dim_R0_le : ∀ W : (R 0).Subvar, (R 0).dim W ≤ t
  /-- Iterated prefix projections `T ↦ T_i` from `R_{t+1}` to `R_i`. -/
  projIter : ∀ (i : Fin (t + 2)), (R (Fin.last (t + 1))).Subvar → (R i).Subvar
  projIter_last : ∀ T, projIter (Fin.last (t + 1)) T = T
  /-- Ambient tuple types over `b` for `0 ≤ i ≤ t + 1` (with harmless ambient extension when
  `Yb` is empty so `stepPt` remains total). -/
  Pt : Fin (t + 2) → Type
  /-- Initial point `b_0 = b ∈ R_0`. -/
  initPt : Pt 0
  /-- The singleton point subvariety `{b_j} ⊆ R_j`. -/
  ptSubvar : ∀ (j : Fin (t + 2)), Pt j → (R j).Subvar
  /-- The slice subvariety `{b_i} × U ⊆ R_{i+1}` over a prefix tuple `b_i` and `U ⊆ Y_b`. -/
  slice : ∀ (i : Fin (t + 1)), Pt i.castSucc → S.Subvar → (R i.succ).Subvar
  /-- Distinct irreducible components of the last-coordinate fiber `T_{i+1}(z)` in `Y_b`. -/
  fiberComps : ∀ (i : Fin (t + 1)), (R (Fin.last (t + 1))).Subvar → Pt i.castSucc → Finset S.Subvar
  /-- Segre projection and hyperplane-section degree bound (Section 3.1). -/
  segre_fiber_deg_bound : ∀ (i : Fin (t + 1)) (T : (R (Fin.last (t + 1))).Subvar) (z : Pt i.castSucc),
    (fiberComps i T z).sum S.deg ≤ (R (Fin.last (t + 1))).deg T
  /-- Product subvarieties `P_i = {b} × Z_1 × ... × Z_i ⊆ R_i`. -/
  prodSubvar : (Fin (t + 1) → S.Subvar) → ∀ i : Fin (t + 2), (R i).Subvar
  prod_relClosed_last : ∀ seq, (∀ i, seq i ∈ Yb.relClosed) →
    prodSubvar seq (Fin.last (t + 1)) ∈ R_last_input.relClosed
  prod_dim_zero : ∀ seq, (∀ i, seq i ∈ Yb.relClosed) →
    (R 0).dim (prodSubvar seq 0) = 0
  prod_dim_succ : ∀ seq, (∀ i, seq i ∈ Yb.relClosed) → ∀ i : Fin (t + 1),
    (R i.succ).dim (prodSubvar seq i.succ) =
      (R i.castSucc).dim (prodSubvar seq i.castSucc) + S.dim (seq i)
  /-- Prefix projection monotonicity: if `P_{t+1} ⊆ T`, then `P_j ⊆ T_j` for every `j`. -/
  proj_mono : ∀ seq T,
    (∀ i, seq i ∈ Yb.relClosed) →
    (R (Fin.last (t + 1))).le (prodSubvar seq (Fin.last (t + 1))) T →
    ∀ j : Fin (t + 2), (R j).le (prodSubvar seq j) (projIter j T)
  /-- Finite-list jointly very general point choice (Section 3.1, lines 567--576): for each
  fixed finite list `G ⊆ Yb.relClosed`, there is a stage-by-stage point selector `stepPt`
  (using independent variables per stage `i`, even for repeated members of `G`) such that
  every `G`-valued sequence yields `{b_{i+1}} ⊆ {b_i} × seq i ⊆ P_{i+1}` and realizes the
  generic flag-orbit dimension `d({b_j}) = d(P_j)` (with no optimality hypothesis). -/
  finite_list_joint_sample : ∀ (G : Finset S.Subvar), (∀ Z ∈ G, Z ∈ Yb.relClosed) →
    ∃ stepPt : ∀ (i : Fin (t + 1)), Pt i.castSucc → S.Subvar → Pt i.succ,
      ∀ (seq : Fin (t + 1) → S.Subvar) (pts : ∀ j : Fin (t + 2), Pt j),
        (∀ i, seq i ∈ G) →
        pts 0 = initPt →
        (∀ i : Fin (t + 1), pts i.succ = stepPt i (pts i.castSucc) (seq i)) →
        (∀ i : Fin (t + 1),
          (R i.succ).le (ptSubvar i.succ (pts i.succ)) (slice i (pts i.castSucc) (seq i)) ∧
          (R i.succ).le (slice i (pts i.castSucc) (seq i)) (prodSubvar seq i.succ)) ∧
        (∀ j : Fin (t + 2), (R j).d (ptSubvar j (pts j)) = (R j).d (prodSubvar seq j))
  /-- Standard algebraic geometry + Fiber Dimension Theorem on `T_{i+1} → T_i`:
  whenever `{z} × U ⊆ T_{i+1}`, some component `W` of `T_{i+1}(z)` contains `U`, satisfies
  `{z} × W ⊆ T_{i+1}`, and obeys `dim T_{i+1} ≤ dim T_i + dim W` (no optimality or
  `d`-increment assumption). -/
  fiber_component_of_slice :
    ∀ (i : Fin (t + 1)) (z : Pt i.castSucc) (U : S.Subvar)
      (T : (R (Fin.last (t + 1))).Subvar),
      U ∈ Yb.relClosed → T ∈ R_last_input.relClosed →
      (R i.succ).le (slice i z U) (projIter i.succ T) →
      ∃ W ∈ fiberComps i T z,
        W ∈ Yb.relClosed ∧
        S.le U W ∧
        (R i.succ).le (slice i z W) (projIter i.succ T) ∧
        (R i.succ).dim (projIter i.succ T) ≤
          (R i.castSucc).dim (projIter i.castSucc T) + S.dim W
  /-- Deligne strictness + OpenAI Lemma 6.2 for the prefix projection `R_{i+1} → R_i`
  on `{z} × W ⊆ T_{i+1}`. -/
  prefix_proj_hodge : ∀ (i : Fin (t + 1)) (z : Pt i.castSucc) (W : S.Subvar)
      (T : (R (Fin.last (t + 1))).Subvar),
      (R i.succ).le (slice i z W) (projIter i.succ T) →
      Nonempty (HodgeStrictProjData
        ((R i.succ).d (slice i z W)) ((R i.succ).d (projIter i.succ T))
        ((R i.castSucc).d (ptSubvar i.castSucc z)) ((R i.castSucc).d (projIter i.castSucc T)))
  /-- Deligne strictness + OpenAI Lemma 6.2 for the last-coordinate projection `R_{i+1} → S`
  on `{z} × U ⊆ {z} × W`. -/
  last_proj_hodge : ∀ (i : Fin (t + 1)) (z : Pt i.castSucc) (U W : S.Subvar),
      S.le U W →
      Nonempty (HodgeStrictProjData
        ((R i.succ).d (slice i z U)) ((R i.succ).d (slice i z W))
        (S.d U) (S.d W))

/-- Explicit inputs for Proposition 3.2 (Sections 3.2--3.3): uniform total degree bound on
`e`-optima for arbitrary irreducible locally closed complex inputs and geometric subquotients
of tensor constructions on a fixed target space `S_V`.

Replaces any assumed `subquotient_drop_mono` inequality with `HodgeGraphSubquotientData`
(Deligne strictness + OpenAI Lemma 6.2 + tensor functoriality); graph identification
`d_{H⊕V} = d_H` (on both `W` and `Z`) and monotonicity of `d_H - d_V` are PROVED in Lean via
`graph_hodge_subquotient_drop_mono`. -/
structure UniformGeometricSystem (S_V : SubvarSpace) where
  /-- The ambient cohomology direct sum `H` (plus Tate line) on the same complex base `S`. -/
  S_H : SubvarSpace
  /-- Identification of subvarieties on `S` carrying both `V` and `H`. -/
  toH : S_V.Subvar → S_H.Subvar
  fromH : S_H.Subvar → S_V.Subvar
  toH_fromH : ∀ W, toH (fromH W) = W
  fromH_toH : ∀ Z, fromH (toH Z) = Z
  toH_le : ∀ {Z W}, S_V.le Z W ↔ S_H.le (toH Z) (toH W)
  toH_relClosed : ∀ {Z X}, S_V.relClosedIn Z X ↔ S_H.relClosedIn (toH Z) (toH X)
  toH_dim : ∀ Z, S_H.dim (toH Z) = S_V.dim Z
  toH_deg : ∀ Z, S_H.deg (toH Z) = S_V.deg Z
  /-- Tensor functoriality + Deligne strictness + OpenAI Lemma 6.2 (Section 3.3):
  the joint generic Mumford--Tate Lie algebra of `H ⊕ V` is the graph of the Hodge-strict
  action `ρ : g_H → g_V`. -/
  subquotient_hodge_graph : ∀ {Z W}, S_V.le Z W →
    Nonempty (HodgeGraphSubquotientData (S_H.d (toH Z)) (S_H.d (toH W)) (S_V.d Z) (S_V.d W))
  /-- Spread arithmetic family `S_arith` over `Q̄` (Section 3.3) containing the complex base
  as a fiber via a Segre embedding preserving `le`, `relClosedIn`, `dim`, `d_H`, and `deg`. -/
  S_arith : SubvarSpace
  spread : S_H.Subvar → S_arith.Subvar
  spread_inj : Function.Injective spread
  spread_le : ∀ {Z W}, S_H.le Z W → S_arith.le (spread Z) (spread W)
  spread_relClosed : ∀ {Z X}, S_H.relClosedIn Z X → S_arith.relClosedIn (spread Z) (spread X)
  spread_unlift : ∀ {X W}, S_arith.relClosedIn W (spread X) →
    ∃ W₀, S_H.relClosedIn W₀ X ∧ spread W₀ = W
  spread_dim : ∀ Z, S_arith.dim (spread Z) = S_H.dim Z
  spread_d : ∀ Z, S_arith.d (spread Z) = S_H.d Z
  spread_deg : ∀ Z, S_arith.deg (spread Z) = S_H.deg Z
  /-- For each degree bound `D : ℕ`, one single fixed universal degree-`D` arithmetic
  repeated product `univInput D` on `univR D (Fin.last (univT D + 1))` satisfying
  Proposition 2.1, such that every irreducible `U` of `S_arith` with `deg U ≤ D` embeds as
  an open subset of some fiber `fam.Yb` over that same `univInput D`. -/
  univT : ℕ → ℕ
  univR : ∀ D : ℕ, Fin (univT D + 2) → SubvarSpace
  univInput : ∀ D : ℕ, LocalClosedInput (univR D (Fin.last (univT D + 1)))
  univArith : ∀ D : ℕ,
    ArithmeticInput (univR D (Fin.last (univT D + 1))) (univInput D)
  univ_fiber_cover : ∀ (D : ℕ) (U : S_arith.Subvar), S_arith.deg U ≤ D →
    ∃ fam : IncidenceFamily S_arith (univT D) (univR D) (univInput D),
      Nonempty (OpenRestrictionData S_arith (S_arith.asInput U) fam.Yb)

/-- Explicit inputs for Section 4 (Lemma 4.1, Lemma 4.2, Proposition 4.3, Theorem 4.4,
Lemma 4.5, Corollary 4.6) on a smooth base `S` admitting a fixed admissible period quotient
`Φ : S^{an} → M^{an} → Γ \ D` (Bakker--Brunebarbe--Tsimerman 2022, Theorem 1.1).

Eliminates ALL paper-specific geometric bypasses:
- Lemma 4.1 is proved in Lean from BBT (2022) algebraic factorization `p : S → M`, Chevalley's
  dense-open image + dominance + Hodge-generic avoidance, `pullbackComps_covers_Z` +
  Noetherian component separation (every component through `Z` equals `Z`), and the textbook
  Fiber Dimension Theorem;
- Lemma 4.2 proves `preimageDomainGerm Z ≤ germOf Z Z` in Lean from CDK (1995, Theorem 1.1)
  detecting-tuple inclusion `M_W ⊆ M_Z`, monotonicity `M_Z ⊆ M_W`, and `S.IsSpecial Z`, then
  applies the local analytic dimension theorem (Krull / Remmert--Stein);
- Lemma 4.5 proves by induction on `b - 1` general hyperplane cuts that any escaping component
  yields a 1-dimensional escaping curve germ, associates to every admissible curve arc `γ`
  its own local chart `curveChart hZ γ : HorizontalArcChartData` independently of escape
  (Griffiths 1968), ties escape to `(curveChart hZ γ).v t ≠ 0`, and refutes escape via
  Mathlib's Grönwall ODE inequality (`horizontal_arc_stays_in_subdomain`);
- Corollary 4.6 proves polarized splitting (`hodge_piece_split_of_definite`), positive-degree
  containment via `complexConj`, wires `graded_simple_lie_generated_by_high_degrees` and
  `descending_ideal_chain_captures_simple_factor` directly into `RatLie q` and `RealLie q r`,
  and derives `Z = S.ambient` from `[BKU, §4.4]` orbit containment inside `preimageDomainGerm Z`. -/
structure PeriodQuotientSystem (S : SubvarSpace) where
  /-- Uniform total-degree bound on `e`-optima (supplied by Proposition 3.2). -/
  uniformBound : UniformGeometricSystem S
  /-- Subgroup inclusion order on generic Mumford--Tate groups in compatible local markings. -/
  mtLe : S.MTGroup → S.MTGroup → Prop
  mtLe_antisymm : ∀ {G₁ G₂}, mtLe G₁ G₂ → mtLe G₂ G₁ → G₁ = G₂
  mtLe_mono : ∀ {Z W}, S.le Z W → mtLe (S.mtGroup Z) (S.mtGroup W)
  /-- Complex points of `S` and pointwise flag-orbit dimension `d({z})`. -/
  Pt : Type
  memPt : Pt → S.Subvar → Prop
  memPt_mono : ∀ {z Z T}, S.le Z T → memPt z Z → memPt z T
  dPt : Pt → ℕ
  d_ge_dPt : ∀ Z z, memPt z Z → dPt z ≤ S.d Z
  /-- BBT (2022, Theorem 1.1) algebraic factorization `p : S → M` with closed analytic
  immersion `ι : M^{an} → Γ \ D`. -/
  ImgSubvar : Type
  imgLe : ImgSubvar → ImgSubvar → Prop
  imgDim : ImgSubvar → ℕ
  imgDim_mono : ∀ {A B}, imgLe A B → imgDim A ≤ imgDim B
  pClosure : S.Subvar → ImgSubvar
  pClosure_mono : ∀ {A B}, S.le A B → imgLe (pClosure A) (pClosure B)
  r_eq_imgDim : ∀ Z, S.r Z = imgDim (pClosure Z)
  ImgPt : Type
  pPt : Pt → ImgPt
  /-- Points with the same image in `M` have the same period in `Γ \ D`, hence isomorphic
  Hodge structures and equal `d({z})` (BBT 2022 Theorem 1.1). -/
  dPt_eq_of_pPt_eq : ∀ {w z}, pPt w = pPt z → dPt w = dPt z
  /-- Irreducible components of `T ∩ p⁻¹(\overline{p(Z)})` (standard algebraic geometry). -/
  pullbackComps : LocalClosedInput S → S.Subvar → S.Subvar → Finset S.Subvar
  pullbackComps_spec : ∀ (X : LocalClosedInput S) (Z T : S.Subvar),
    Z ∈ X.relClosed → T ∈ X.relClosed → S.le Z T →
    ∀ W ∈ pullbackComps X Z T, W ∈ X.relClosed ∧ S.le W T ∧ imgLe (pClosure W) (pClosure Z)
  /-- Since `Z ⊆ T ∩ p⁻¹(\overline{p(Z)})` is irreducible, at least one irreducible
  component of `T ∩ p⁻¹(\overline{p(Z)})` contains `Z` (preventing vacuous empty lists). -/
  pullbackComps_covers_Z : ∀ (X : LocalClosedInput S) (Z T : S.Subvar),
    Z ∈ X.relClosed → T ∈ X.relClosed → S.le Z T →
    ∃ W ∈ pullbackComps X Z T, S.le Z W
  /-- Chevalley's dense-open image theorem + dominance + Hodge-generic avoidance on `W`:
  because `p(Z)` contains a dense open of `\overline{p(Z)}` and `W` dominates the same
  closure `\overline{p(Z)}`, the nonempty open preimage of that dense open in `W` meets
  the very general (Hodge-generic) locus of `W`, giving `w ∈ W` with `dPt w = d(W)` and
  `p(w) = p(z)` for some `z ∈ Z`. -/
  chevalley_hodge_generic_over_Z : ∀ (X : LocalClosedInput S) (Z T : S.Subvar),
    Z ∈ X.relClosed → T ∈ X.relClosed → S.le Z T →
    ∀ W ∈ pullbackComps X Z T,
      imgLe (pClosure Z) (pClosure W) → imgLe (pClosure W) (pClosure Z) →
      ∃ w z : Pt, memPt w W ∧ memPt z Z ∧ dPt w = S.d W ∧ pPt w = pPt z
  /-- Local fiber germs of `p|_T` and `p|_Z` at a point `z` (textbook algebraic geometry). -/
  FiberGerm : Type
  fiberGermOf : S.Subvar → Pt → FiberGerm
  fiberGermDim : FiberGerm → ℕ
  /-- Noetherian component separation: if `Z` itself is an irreducible component of
  `T ∩ p⁻¹(\overline{p(Z)})` and every component containing `Z` equals `Z`, then at a
  general point `z ∈ Z` (off the finitely many other components) the fiber germ of `p|_T`
  coincides with that of `p|_Z`, whose dimension is the generic fiber dimension `f(Z)`. -/
  general_pt_fiber_germ_eq : ∀ (X : LocalClosedInput S) (Z T : S.Subvar),
    Z ∈ X.relClosed → T ∈ X.relClosed → S.le Z T →
    Z ∈ pullbackComps X Z T →
    (∀ W ∈ pullbackComps X Z T, S.le Z W → W = Z) →
    ∃ z : Pt, memPt z Z ∧ fiberGermOf T z = fiberGermOf Z z ∧
      fiberGermDim (fiberGermOf Z z) = S.fiberDim Z
  /-- Textbook Fiber Dimension Theorem: every fiber of `p|_T` at a point `z ∈ T` has local
  dimension at least the generic fiber dimension `f(T) = dim T - r(T)`. -/
  fiber_dim_thm : ∀ (T : S.Subvar) (z : Pt),
    memPt z T → S.fiberDim T ≤ fiberGermDim (fiberGermOf T z)
  /-- Local analytic germs at a very general smooth point of a subvariety `Z`. -/
  LocalGerm : S.Subvar → Type
  germOf : ∀ (Z : S.Subvar), S.Subvar → LocalGerm Z
  germLe : ∀ {Z : S.Subvar}, LocalGerm Z → LocalGerm Z → Prop
  germDim : ∀ {Z : S.Subvar}, LocalGerm Z → ℕ
  IsIrredGerm : ∀ {Z : S.Subvar}, LocalGerm Z → Prop
  germInter : ∀ {Z : S.Subvar}, LocalGerm Z → LocalGerm Z → LocalGerm Z
  germLe_refl : ∀ {Z} (A : LocalGerm Z), germLe A A
  germLe_trans : ∀ {Z} {A B C : LocalGerm Z}, germLe A B → germLe B C → germLe A C
  germDim_mono : ∀ {Z} {A B : LocalGerm Z}, germLe A B → germDim A ≤ germDim B
  germDim_of : ∀ (Z U : S.Subvar), S.le Z U → germDim (germOf Z U) = S.dim U
  germInter_le_left : ∀ {Z} (A B : LocalGerm Z), germLe (germInter A B) A
  germInter_le_right : ∀ {Z} (A B : LocalGerm Z), germLe (germInter A B) B
  germInter_eq_left_of_le : ∀ {Z} {A B : LocalGerm Z}, germLe A B → germInter A B = A
  /-- Noetherian irreducible component decomposition of analytic germs: if `A ⊈ B`, then
  some irreducible component germ `C` of `A` satisfies `C ⊈ B`. -/
  exists_irred_comp_not_le : ∀ {Z : S.Subvar} {A B : LocalGerm Z},
    ¬ germLe A B → ∃ C : LocalGerm Z, IsIrredGerm C ∧ germLe C A ∧ ¬ germLe C B
  /-- Proper closed analytic subgerm of an irreducible germ has strictly smaller dimension. -/
  proper_subgerm_dim_lt : ∀ {Z : S.Subvar} {C E : LocalGerm Z},
    IsIrredGerm C → ¬ germLe C E → germDim (germInter C E) < germDim C
  /-- Standard general hyperplane cut through `z`: on an analytic germ `C` of dimension
  `m ≥ 2` and a subgerm `E` with `dim (C ∩ E) < m`, a general hyperplane cut through `z`
  produces `C' ⊆ C` with `dim C' = m - 1` and `dim (C' ∩ E) < m - 1`. -/
  general_hyperplane_cut : ∀ {Z : S.Subvar} {C E : LocalGerm Z},
    2 ≤ germDim C → germDim (germInter C E) < germDim C →
    ∃ C' : LocalGerm Z, germLe C' C ∧ germDim C' = germDim C - 1 ∧
      germDim (germInter C' E) < germDim C'
  /-- Relation `CutOutByEqs branch zeroGerm k`: `zeroGerm` is the common zero-locus germ of
  `k` holomorphic defining functions on an analytic branch `branch`. -/
  CutOutByEqs : ∀ {Z : S.Subvar}, LocalGerm Z → LocalGerm Z → ℕ → Prop
  /-- General local analytic dimension theorem (Krull / Remmert--Stein). -/
  analytic_dim_thm : ∀ {Z : S.Subvar} {branch zeroGerm : LocalGerm Z} {k : ℕ},
    CutOutByEqs branch zeroGerm k → germDim branch ≤ germDim zeroGerm + k
  /-- Local preimage germ of the Mumford--Tate domain `D_Z` at a very general smooth point
  of `Z`. -/
  preimageDomainGerm : ∀ Z : S.Subvar, LocalGerm Z
  /-- A 0-dimensional irreducible germ through `z ∈ Z` is the reduced point `{z}`, which maps
  into `D_Z`. -/
  irred_zero_dim_le_preimage : ∀ {Z : S.Subvar} {C : LocalGerm Z},
    IsIrredGerm C → germDim C = 0 → germLe C (preimageDomainGerm Z)
  /-- CDK (1995, Theorem 1.1) + OpenAI Lemma 6.1 detecting tuple (Section 4.3): every
  irreducible component germ `C` of `preimageDomainGerm Z` at a very general smooth point
  `z ∈ Z` (avoiding countably many proper intersections) lifts to a bounded-norm Hodge locus
  whose closed image `W ⊇ Z` carries the flat detecting tuple (`M_W ⊆ M_Z`, i.e.,
  `mtLe (mtGroup W) (mtGroup Z)`) and contains `C`. Equality `M_W = M_Z` and `W = Z` for
  special `Z` are PROVED in Lean. -/
  cdk_preimage_comp_le_subvar : ∀ (Z : S.Subvar) (C : LocalGerm Z),
    IsIrredGerm C → germLe C (preimageDomainGerm Z) →
    ∃ W : S.Subvar, S.isClosed W ∧ S.le Z W ∧ mtLe (S.mtGroup W) (S.mtGroup Z) ∧
      germLe C (germOf Z W)
  /-- Lemma 4.2 local defining system (OpenAI Lemma 6.2 + complex submanifold equations):
  pulling back the `d(U) - d(Z)` local defining equations of `D_Z ⊆ D_U` to an irreducible
  analytic branch of `U` at `z` (of dimension `dim U`) yields a zero germ contained in the
  local preimage of `D_Z`. -/
  domain_defining_system : ∀ (Z U : S.Subvar),
    S.IsSpecial Z → S.isClosed U → S.le Z U →
    ∃ (branch zeroGerm : LocalGerm Z),
      germDim branch = S.dim U ∧
      CutOutByEqs branch zeroGerm (S.d U - S.d Z) ∧
      germLe zeroGerm (preimageDomainGerm Z)
  /-- Closed algebraic subset `B = p⁻¹(M_sing)` (Section 4.4, BBT Theorem 1.1 + BKU
  Definition 2.2 singularity clause). -/
  singPreimage : ClosedAlgSubset S
  singPreimage_proper : S.ambient ∉ singPreimage.mem
  /-- Rank `h(Z) = dim g_Z^{-1}` of the horizontal tangent bundle of `D_Z` (Section 4.5,
  BKU Section 5.3). -/
  h : S.Subvar → ℕ
  h_mono : ∀ {Z W}, S.le Z W → h Z ≤ h W
  /-- Lemma 4.5 local horizontal defining system: pulling back the `h(S) - h(Z)` local
  defining functions of `D_Z` with independent differentials on `H` produces `horizZeroGerm Z`
  on `S` cut out by `h(S) - h(Z)` holomorphic equations. -/
  horizZeroGerm : ∀ Z : S.Subvar, LocalGerm Z
  horiz_cut_out : ∀ {Z : S.Subvar}, S.IsSpecial Z →
    CutOutByEqs (germOf Z S.ambient) (horizZeroGerm Z) (h S.ambient - h Z)
  /-- Admissible holomorphic curve arcs on `(S, z)` lying in `horizZeroGerm Z` (1D
  normalization). -/
  CurveArc : S.Subvar → Type
  curveEscapesPreimage : ∀ {Z : S.Subvar}, CurveArc Z → Prop
  /-- Textbook normalization of a 1-dimensional analytic curve germ: any 1-dimensional curve
  germ `Γ ⊆ horizZeroGerm Z` not contained in `preimageDomainGerm Z` admits a holomorphic
  branch parametrization `γ : (Δ, 0) → (S, z)` escaping `preimageDomainGerm Z`. -/
  normalize_curve_germ : ∀ {Z : S.Subvar} (Γ : LocalGerm Z),
    germLe Γ (horizZeroGerm Z) → germDim Γ = 1 → ¬ germLe Γ (preimageDomainGerm Z) →
    ∃ γ : CurveArc Z, curveEscapesPreimage γ
  /-- Griffiths transversality (Griffiths 1968) + local holomorphic frame of `E = TN ∩ H`
  tangent to `D_Z` along `D_Z` (Lemma 4.5): EVERY admissible curve arc `γ` in
  `horizZeroGerm Z` pushes forward along a ray to its own real `C^1` horizontal arc in a
  local `(u, v)` chart (`curveChart hZ γ : HorizontalArcChartData`), independently of
  whether `γ` escapes. -/
  curveChart : ∀ {Z : S.Subvar}, S.IsSpecial Z → CurveArc Z → HorizontalArcChartData
  /-- Leaving `preimageDomainGerm Z` means the transverse coordinate `v` of `γ`'s own local
  chart `curveChart hZ γ` becomes nonzero at some `t ∈ [0, T]`. Refuted unconditionally in
  Lean via Mathlib Grönwall ODE uniqueness (`horizontal_arc_stays_in_subdomain`). -/
  curveEscapes_imp_chart_ne_zero : ∀ {Z : S.Subvar} (hZ : S.IsSpecial Z) (γ : CurveArc Z),
    curveEscapesPreimage γ →
    ∃ t ∈ Set.Icc 0 (curveChart hZ γ).T, (curveChart hZ γ).v t ≠ 0
  /-- Finite set of negative Hodge degrees (`i < 0`) of `g_ℂ`, containing `-1`. -/
  negDegrees : Finset ℤ
  negOne_mem : (-1 : ℤ) ∈ negDegrees
  /-- Nonnegative grading codimension `Δ(Z, i) = dim g^i - dim g_Z^i` in degree `i < 0`. -/
  gradeDrop : S.Subvar → ℤ → ℕ
  gradeDrop_negOne : ∀ Z, S.IsSpecial Z → gradeDrop Z (-1) = h S.ambient - h Z
  gradeDrop_sum : ∀ Z, S.IsSpecial Z →
    negDegrees.sum (fun i => gradeDrop Z i) = S.d S.ambient - S.d Z
  /-- Rational simple factors of the connected algebraic monodromy Lie algebra `h`
  (BKU Sections 4.2 & 4.6; no global simplicity assumption). Each factor `q` is an actual
  finite-dimensional simple `ℚ`-Lie algebra `RatLie q`. -/
  RatSimpleFactor : Type
  RatLie : RatSimpleFactor → Type
  [ratLieRing : ∀ q, LieRing (RatLie q)]
  [ratLieAlg : ∀ q, LieAlgebra ℚ (RatLie q)]
  [ratLieFin : ∀ q, Module.Finite ℚ (RatLie q)]
  [ratLieSimple : ∀ q, LieAlgebra.IsSimple ℚ (RatLie q)]
  /-- The `ℚ`-subspace `s_q ∩ g_Z` of the rational simple factor `RatLie q`. -/
  gZInterRat : S.Subvar → ∀ q : RatSimpleFactor, Submodule ℚ (RatLie q)
  /-- Simple real factors of each rational simple factor `q` (BKU Sections 4.2 & 4.6).
  Each factor `r` is an actual finite-dimensional simple `ℝ`-Lie algebra `RealLie q r`
  embedding onto a nonzero `ℝ`-Lie ideal `realIdeal q r` of `ℝ ⊗[ℚ] RatLie q`. -/
  RealSimpleFactor : RatSimpleFactor → Type
  RealLie : ∀ q : RatSimpleFactor, RealSimpleFactor q → Type
  [realLieRing : ∀ q r, LieRing (RealLie q r)]
  [realLieAlg : ∀ q r, LieAlgebra ℝ (RealLie q r)]
  [realLieFin : ∀ q r, Module.Finite ℝ (RealLie q r)]
  [realLieSimple : ∀ q r, LieAlgebra.IsSimple ℝ (RealLie q r)]
  realIdeal : ∀ q, RealSimpleFactor q → LieIdeal ℝ (ℝ ⊗[ℚ] RatLie q)
  realIdeal_ne_bot : ∀ q r, realIdeal q r ≠ ⊥
  realEmbed : ∀ q r, RealLie q r →ₗ⁅ℝ⁆ ℝ ⊗[ℚ] RatLie q
  realIdeal_le_range : ∀ q r (x : ℝ ⊗[ℚ] RatLie q),
    x ∈ realIdeal q r → ∃ v : RealLie q r, realEmbed q r v = x
  /-- Hodge level of each simple real factor (BKU Definitions 4.13 and 4.15). -/
  realLevel : ∀ q : RatSimpleFactor, RealSimpleFactor q → ℕ
  /-- Graded Hodge Lie algebra structure on a real simple factor of level `≥ 3`
  (BKU Sections 4.2, 4.6, Proposition 7.4 on the noncompact part + semisimple Killing form)
  together with polarized Hodge-Hermitian definiteness on `L^1` (from which
  `L^{±1} ≤ K^{±1} ⊔ (K^⊥)^{±1}` is PROVED in Lean via `hodge_piece_split_of_definite`). -/
  realHodgeData : ∀ q r, 3 ≤ realLevel q r → RealGradedHodgeLieData (RealLie q r)
  realHodge_pol_definite : ∀ q r (h3 : 3 ≤ realLevel q r) (x : ℂ ⊗[ℝ] RealLie q r),
    x ∈ (realHodgeData q r h3).piece 1 → x ≠ 0 →
      (realHodgeData q r h3).B x (complexConj x) ≠ 0
  /-- Complexified intersection `l_ℂ ∩ g_{Z,ℂ}` as a conjugation-invariant `ℂ`-Lie subalgebra
  of `ℂ ⊗[ℝ] RealLie q r`. -/
  gZInterRealC : S.Subvar → ∀ q r, LieSubalgebra ℂ (ℂ ⊗[ℝ] RealLie q r)
  gZInterRealC_conj : ∀ Z q r (w : ℂ ⊗[ℝ] RealLie q r),
    w ∈ gZInterRealC Z q r → complexConj w ∈ gZInterRealC Z q r
  /-- Real elements in `l_ℂ ∩ g_{Z,ℂ}` embed into `ℝ ⊗_ℚ (s_q ∩ g_Z)`. -/
  gZInterRealC_real_mem : ∀ Z q r (v : RealLie q r),
    (1 : ℂ) ⊗ₜ[ℝ] v ∈ gZInterRealC Z q r →
    realEmbed q r v ∈
      Submodule.span ℝ (Set.range (fun a : gZInterRat Z q => (1 : ℝ) ⊗ₜ[ℚ] (a : RatLie q)))
  /-- Every negative degree `i ≤ -2` where `l^i ≠ 0` lies in `negDegrees` (since `l ⊆ g`). -/
  realHodge_negDeg_mem : ∀ q r (h3 : 3 ≤ realLevel q r) (i : ℤ),
    i ≤ -2 → i ∈ negDegrees ∨ (realHodgeData q r h3).piece i = ⊥
  /-- When `gradeDrop Z i = 0` (`g_Z^i = g^i`), `l_ℂ ∩ g_{Z,ℂ}` contains `l^i`. -/
  gZInterRealC_piece_of_drop_zero : ∀ Z q r (h3 : 3 ≤ realLevel q r),
    S.IsSpecial Z → ∀ i ∈ negDegrees, gradeDrop Z i = 0 →
    ((realHodgeData q r h3).piece i : Set (ℂ ⊗[ℝ] RealLie q r)) ⊆ (gZInterRealC Z q r : Set _)
  /-- Monodromy orbit containment (BKU Section 4.4, before Notation 4.2): if `g_Z` contains
  every rational simple factor `RatLie q` of `h` (`s_q ∩ g_Z = s_q`), then `H ⊆ G_Z` and the
  lifted period image of `S` through the marked flag lies in its `H(ℝ)^∘`-orbit inside `D_Z`,
  i.e. `germOf Z S.ambient ≤ preimageDomainGerm Z`. The contradiction `Z = S.ambient` is
  PROVED in Lean from `special_preimage_germ_le` and `dim_lt_of_relClosed_ne`. -/
  monodromy_orbit_in_preimage : ∀ Z, S.IsSpecial Z →
    (∀ q : RatSimpleFactor, gZInterRat Z q = ⊤) →
    germLe (germOf Z S.ambient) (preimageDomainGerm Z)

attribute [instance]
  PeriodQuotientSystem.ratLieRing PeriodQuotientSystem.ratLieAlg
  PeriodQuotientSystem.ratLieFin PeriodQuotientSystem.ratLieSimple
  PeriodQuotientSystem.realLieRing PeriodQuotientSystem.realLieAlg
  PeriodQuotientSystem.realLieFin PeriodQuotientSystem.realLieSimple

namespace PeriodQuotientSystem

/-- Level at least three in the sense of Baldi--Klingler--Ullmo Definitions 4.13 and 4.15:
every rational simple factor of the connected algebraic monodromy group admits a simple real
factor of Hodge level at least three. -/
def levelGeThree {S : SubvarSpace} (P : PeriodQuotientSystem S) : Prop :=
  ∀ q : P.RatSimpleFactor, ∃ r : P.RealSimpleFactor q, 3 ≤ P.realLevel q r

end PeriodQuotientSystem

/-- Explicit inputs for Theorem 1.1 on the original smooth irreducible quasi-projective
complex base `S` (Sections 1, 4.1, and 4.6): a geometric variation with uniform degree bound
(Proposition 3.2) admitting a connected finite étale cover `ν : S' → S` (possibly identity)
to a base with a fixed admissible period quotient (`PeriodQuotientSystem`). -/
structure GeometricVHSSystem (S : SubvarSpace) where
  /-- Uniform `e`-optima degree bound directly in the original embedding of `S`. -/
  uniformS : UniformGeometricSystem S
  /-- Connected finite étale cover `S'` (possibly identity) admitting a fixed admissible
  period quotient (Section 4.1 & 4.6, OpenAI Lemma 6.3). -/
  coverBase : SubvarSpace
  cover : PeriodQuotientSystem coverBase
  /-- Finite étale covering map `ν : S' → S` on relatively closed subvarieties of full
  preimages. -/
  nu : coverBase.Subvar → S.Subvar
  /-- Full inverse image `ν⁻¹(X)` of a locally closed input `X : LocalClosedInput S`. -/
  preimageInput : LocalClosedInput S → LocalClosedInput coverBase
  preimageInput_ambient :
    (preimageInput S.ambientInput).relClosed = { Z' | coverBase.isClosed Z' }
  nu_ambient : nu coverBase.ambient = S.ambient
  nu_relClosed : ∀ {X : LocalClosedInput S} {W'},
    W' ∈ (preimageInput X).relClosed → nu W' ∈ X.relClosed
  nu_mono : ∀ {X : LocalClosedInput S} {Z' W'},
    Z' ∈ (preimageInput X).relClosed → W' ∈ (preimageInput X).relClosed →
    coverBase.le Z' W' → S.le (nu Z') (nu W')
  nu_dim : ∀ {X : LocalClosedInput S} {Z'},
    Z' ∈ (preimageInput X).relClosed → coverBase.dim Z' = S.dim (nu Z')
  nu_d : ∀ {X : LocalClosedInput S} {Z'},
    Z' ∈ (preimageInput X).relClosed → coverBase.d Z' = S.d (nu Z')
  nu_r : ∀ {X : LocalClosedInput S} {Z'},
    Z' ∈ (preimageInput X).relClosed → coverBase.r Z' = S.r (nu Z')
  /-- Generic Mumford--Tate groups compared along nested inclusions in compatible markings
  within a common full preimage. -/
  nu_mtGroup_iff : ∀ {X : LocalClosedInput S} {Z' W'},
    Z' ∈ (preimageInput X).relClosed → W' ∈ (preimageInput X).relClosed →
    coverBase.le Z' W' →
    (coverBase.mtGroup Z' = coverBase.mtGroup W' ↔ S.mtGroup (nu Z') = S.mtGroup (nu W'))
  /-- Existence of a dominating component `Z'` in `ν⁻¹(X)` over any `Z` relatively closed in `X`. -/
  lift_exists : ∀ {X : LocalClosedInput S} {Z}, Z ∈ X.relClosed →
    ∃ Z', Z' ∈ (preimageInput X).relClosed ∧ nu Z' = Z
  /-- Finite-flatness lifting of enlargements in the full preimage `ν⁻¹(X)` (Section 4.6). -/
  lift_enlargement : ∀ {X : LocalClosedInput S} {Z W Z'},
    Z ∈ X.relClosed → W ∈ X.relClosed → S.le Z W →
    Z' ∈ (preimageInput X).relClosed → nu Z' = Z →
    ∃ W', W' ∈ (preimageInput X).relClosed ∧ nu W' = W ∧ coverBase.le Z' W'

namespace GeometricVHSSystem

/-- Singular-image atypicality locus on the original base `S` for the fixed admissible
period quotient on the cover `S'` (Sections 1, 4.1, and 4.6): the image under `ν` of the
singular-image locus upstairs (or the locus on `S` itself when `ν = id`). -/
def singLocusS {S : SubvarSpace} (G : GeometricVHSSystem S) : Set S.Subvar :=
  { Z | ∃ Z', G.nu Z' = Z ∧ Z' ∈ G.cover.singPreimage.mem }

/-- Level at least three on `S`: unchanged under passage to the finite-index monodromy
subgroup of the connected finite étale cover `S' → S` (Section 4.6). -/
def levelGeThree {S : SubvarSpace} (G : GeometricVHSSystem S) : Prop :=
  G.cover.levelGeThree

end GeometricVHSSystem

end GeometricHodgeZP
