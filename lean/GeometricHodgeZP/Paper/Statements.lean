-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.DefectAndOptima
public import GeometricHodgeZP.Defs.LieAlgebraCore
public import GeometricHodgeZP.Defs.HodgeProjection
public import GeometricHodgeZP.Defs.HorizontalODE
public import GeometricHodgeZP.Defs.PathGeometric
public import GeometricHodgeZP.Defs.GeometricInterfaces
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
import GeometricHodgeZP.Proofs.ArithmeticDescent
import GeometricHodgeZP.Proofs.HodgeProjection
import GeometricHodgeZP.Proofs.HorizontalODE
import GeometricHodgeZP.Proofs.PathGeometric
import GeometricHodgeZP.Proofs.IncidenceCore
import GeometricHodgeZP.Proofs.Uniformity
import GeometricHodgeZP.Proofs.PeriodAndAtypical
import GeometricHodgeZP.Proofs.HighLevel
import GeometricHodgeZP.Proofs.LieAlgebraCore
import GeometricHodgeZP.Proofs.RankComparison
import GeometricHodgeZP.Proofs.Witnesses

@[expose] public section

namespace GeometricHodgeZP

open scoped BigOperators TensorProduct

/-! ### Main Results (Section 1: Theorem 1.1) -/

/-- Theorem 1.1(1)(a): For a geometric variation of Hodge structure on a smooth irreducible
quasi-projective complex base `S`, the atypical Hodge locus is a finite union of atypical
special subvarieties, including both the numerical and singular-image clauses of
Baldi--Klingler--Ullmo Definition 2.2 (with the fixed admissible period quotient and
finite-cover convention of Sections 4.1 and 4.6). -/
theorem main_atypical_finite_union {S : SubvarSpace} (G : GeometricVHSSystem S) :
    S.IsFiniteUnionOf { Z | S.IsAtypical G.singLocusS Z } :=
  main_atypical_finite_union_proof G

/-- Theorem 1.1(1)(b): If the geometric variation has level at least three in the sense of
Baldi--Klingler--Ullmo Definition 4.15 (every rational simple factor of the connected
algebraic monodromy group admits a simple real factor of Hodge level at least three), then
the entire strict Hodge locus on `S` is algebraic (a finite union of proper special
subvarieties). -/
theorem main_high_level_algebraic {S : SubvarSpace} (G : GeometricVHSSystem S)
    (hlev : G.levelGeThree) :
    S.IsFiniteUnionOf { Z | S.IsProperSpecial Z } :=
  main_high_level_algebraic_proof G hlev

/-- Theorem 1.1(2): There is a function `C : ℕ → ℕ`, depending only on the fixed embedded
base and geometric variation, such that every irreducible locally closed complex `X ⊆ S`
satisfies `O_δ(X) ⊆ O_e(X)` and `Σ(X) = ∑_{Z ∈ O_e(X)} deg Z ≤ C(deg X)`. -/
theorem main_defect_inclusion_and_degree_bound {S : SubvarSpace} (G : GeometricVHSSystem S) :
    ∃ C : ℕ → ℕ, ∀ X : S.Subvar,
      S.deltaOptima X ⊆ S.eOptima X ∧ S.sigmaE X ≤ (C (S.deg X) : ENat) :=
  main_defect_inclusion_and_degree_bound_proof G

/-! ### Section 2: Finiteness on a Fixed Algebraic Input -/

/-- Proposition 2.1: On a smooth quasi-projective base `S` over `Q̄` with a finite direct sum
of geometric cohomology variations over `Q̄`, every general (possibly empty or reducible)
locally closed `X ⊂ S` over `Q̄` has only finitely many `e`-optimal subvarieties in `X_ℂ`,
and each is defined over `Q̄`. -/
theorem arithmetic_optima_finite_and_descent {S : SubvarSpace} {X : LocalClosedInput S}
    (A : ArithmeticInput S X) :
    (S.eOptimaIn X).Finite ∧ ∀ Z, S.IsEOptimalIn X Z → A.baseDescent.DefinedOverQbar Z :=
  arithmetic_optima_finite_and_descent_proof A

/-! ### Section 3: Uniformity Without an Arithmetic Base Field -/

/-- Lemma 3.1 (One section for a whole fiber): For a quasi-projective parameter variety `B`
of dimension `t` with constant variation (allowing positive flag-orbit dimension via
monotonicity `d(P_0) ≤ d(T_0)`), a relatively closed family `Y ⊂ B × S`, a possibly empty
or reducible fiber `Y_b`, and repeated fiber product container `R_last_input` in `R_{t+1}`,
one has `Σ(Y_b) ≤ Σ(R_{t+1})`. -/
theorem common_section_fiber_bound {S : SubvarSpace} {t : ℕ}
    {R : Fin (t + 2) → SubvarSpace}
    {R_last_input : LocalClosedInput (R (Fin.last (t + 1)))}
    (F : IncidenceFamily S t R R_last_input) :
    S.sigmaEIn F.Yb ≤ (R (Fin.last (t + 1))).sigmaEIn R_last_input :=
  common_section_fiber_bound_proof F

/-- Proposition 3.2: For a fixed geometric variation (including subquotients of tensor
constructions on cohomology variations), the sum of degrees of all `e`-optima of an
irreducible locally closed complex `X ⊆ S` is bounded by a function of `deg X`. -/
theorem uniform_e_optima_degree_bound {S_V : SubvarSpace} (U : UniformGeometricSystem S_V) :
    ∃ C : ℕ → ℕ, ∀ X : S_V.Subvar, S_V.sigmaE X ≤ (C (S_V.deg X) : ENat) :=
  uniform_e_optima_degree_bound_proof U

/-! ### Section 4: Period Dimension, Singular Images, and High Level -/

/-- Lemma 4.1: On a base with an admissible period quotient, every `δ`-optimal subvariety of
a general (possibly empty or reducible) locally closed input `X ⊆ S` is `e`-optimal in `X`. -/
theorem delta_optimal_is_e_optimal {S : SubvarSpace} (P : PeriodQuotientSystem S)
    (X : LocalClosedInput S) :
    S.deltaOptimaIn X ⊆ S.eOptimaIn X :=
  delta_optimal_is_e_optimal_proof P X

/-- Lemma 4.2: For a special subvariety `Z` and a closed irreducible `U ⊆ S` containing `Z`,
`dim U - dim Z ≤ d(U) - d(Z)`. -/
theorem special_codimension_le_orbit_drop {S : SubvarSpace} (P : PeriodQuotientSystem S)
    (Z U : S.Subvar) (hZ : S.IsSpecial Z) (hU : S.isClosed U) (hZU : S.le Z U) :
    S.dim U - S.dim Z ≤ S.d U - S.d Z :=
  special_codimension_le_orbit_drop_proof P Z U hZ hU hZU

/-- Proposition 4.3: For any closed algebraic subset `B ⊆ S`, there are only finitely many
special subvarieties maximal among those contained in `B`, and each is `e`-optimal in every
irreducible component of `B` containing it. -/
theorem maximal_special_in_closed_finite_and_optimal {S : SubvarSpace}
    (P : PeriodQuotientSystem S) (B : ClosedAlgSubset S) :
    { Z | S.IsMaximalSpecialIn B.mem Z }.Finite ∧
    ∀ Z, S.IsMaximalSpecialIn B.mem Z →
      ∀ Y ∈ B.components, S.le Z Y → S.IsEOptimal Y Z :=
  maximal_special_in_closed_finite_and_optimal_proof P B

/-- Theorem 4.4: On a base with an admissible period quotient, the atypical Hodge locus of `V`
is a finite union of atypical special subvarieties, with no restriction on period dimension
and covering both clauses of Baldi--Klingler--Ullmo Definition 2.2. -/
theorem atypical_hodge_locus_finite_union {S : SubvarSpace} (P : PeriodQuotientSystem S) :
    S.IsFiniteUnionOf { Z | S.IsAtypical P.singPreimage.mem Z } :=
  atypical_hodge_locus_finite_union_proof P

/-- Lemma 4.5: For a special subvariety `Z`, `dim S - dim Z ≤ h(S) - h(Z)`, where `h` is the
rank of the horizontal tangent bundle of the corresponding Mumford--Tate domain. -/
theorem special_codimension_le_horizontal_drop {S : SubvarSpace} (P : PeriodQuotientSystem S)
    (Z : S.Subvar) (hZ : S.IsSpecial Z) :
    S.dim S.ambient - S.dim Z ≤ P.h S.ambient - P.h Z :=
  special_codimension_le_horizontal_drop_proof P Z hZ

/-- Corollary 4.6: If `V` has level at least three in the sense of Baldi--Klingler--Ullmo
Definitions 4.13 and 4.15, the entire strict Hodge locus is algebraic (a finite union of
proper special subvarieties), with no simplicity assumption on the adjoint generic
Mumford--Tate group. Wired directly through `hodge_piece_split_of_definite`,
`graded_simple_lie_generated_by_high_degrees`, and
`descending_ideal_chain_captures_simple_factor`. -/
theorem high_level_strict_hodge_locus_algebraic {S : SubvarSpace}
    (P : PeriodQuotientSystem S) (hlev : P.levelGeThree) :
    S.IsFiniteUnionOf { Z | S.IsProperSpecial Z } :=
  high_level_strict_hodge_locus_algebraic_proof P hlev

/-! ### Unconditional Core Deductions (Pure Mathlib, Zero External Inputs) -/

/-- Section 2.1 (countability): If every `e`-optimum of a general locally closed input `X`
lifts to a member of countably many finite families with `d(W) ≤ d(Z)`, then `O_e(X)` is
countable. -/
theorem e_optima_countable_of_finite_lifts (S : SubvarSpace) (X : LocalClosedInput S)
    {ι : Type*} [Countable ι] (fam : ι → Finset S.Subvar)
    (hlift : ∀ Z, S.IsEOptimalIn X Z →
      ∃ i : ι, ∃ W ∈ fam i, W ∈ X.relClosed ∧ S.le Z W ∧ S.d W ≤ S.d Z) :
    (S.eOptimaIn X).Countable :=
  e_optima_countable_of_finite_lifts_proof S X fam hlift

/-- Section 2.1 (orbit countability): Any group action preserving a countable subset `P` gives
every element of `P` a countable orbit. -/
theorem countable_orbit_forces_algebraic {G α : Type*} [Group G] (act : G → α → α)
    (P : Set α) (hP : P.Countable) (hact : ∀ g x, x ∈ P → act g x ∈ P)
    {x : α} (hx : x ∈ P) :
    (Set.range (fun g : G => act g x)).Countable :=
  countable_orbit_forces_algebraic_proof act P hP hact hx

/-- Section 2.2 (arbitrary-degree path-geometricity of smooth projective cohomology):
for any finite direct sum of smooth projective cohomology summands in arbitrary degrees `k`,
cohomology vanishing for `k > 2b`, affine replacement (`b + N ≥ k`), iterated Hamm--Lê
(1985, Theorem 1.1.3(ii)) affine hyperplane cuts down to relative dimension `k`, and OpenAI
Proposition 10.1 / Theorem 10.4 imply path-geometricity on the level cover. Wired directly
into Proposition 2.1. -/
theorem path_geometric_of_smooth_proj_cohomology (D : SmoothProjCohomologyData) :
    D.IsPathGeomLevel :=
  path_geometric_of_smooth_proj_cohomology_proof D

/-- Section 2.3 (residue-to-characteristic-zero lifting under gap): Given moderate-ring
matrices `(J, Ω, P_0)` over an integral domain `R` with injection `ι : R →+* K` and residue
map `π : R →+* κ`, if every nonzero square minor of `[J; Ω]` and `[J; Ω; P_0]` has nonzero
residue and `s` vectors in `ker [J_κ; Ω_κ]` have `P_0`-independent images over `κ`, then
there exist `s` vectors in `ker J_K ∩ ker Ω_K` whose `P_0`-images are linearly independent
over `K`. Wired directly into Proposition 2.1. -/
theorem residue_lift_sample_vecs_of_gap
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
      LinearIndependent K (fun i => (P0_mat.map ι).mulVec (v i).1) :=
  residue_lift_sample_vecs_of_gap_proof ι hι π J Ω_mat P0_mat hgapA hgapB s vbar hvJ hvΩ hind

/-- Section 2.3 (tangent-space difference-map rank-nullity bound, valid for all `s ≥ 0`
including `s = 0`): on `T = T_q T`, if `ker Ω ⊆ ker (diff ∘ dπ)` and `s` vectors in `ker Ω`
have linearly independent images under `baseProj ∘ dπ`, then
`rank (diff ∘ dπ) + s ≤ rank dπ`. -/
theorem stacked_kernel_projection_rank_ge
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
      Module.finrank k (LinearMap.range dπ) :=
  stacked_kernel_projection_rank_ge_proof Ω dπ diff baseProj hker s v hvΩ hind

/-- Section 2.3 (defect inequality): `d(Y) + s ≤ rank(dπ) ≤ dim Y + d(Z)` implies
`e(Y) ≤ e(Z)` (for all `s ≥ 0`, including `s = 0`). -/
theorem rank_comparison_forces_e_le (dZ dimZ dY dimY rPi : ℕ)
    (h1 : dY + dimZ ≤ rPi) (h2 : rPi ≤ dimY + dZ) :
    (dY : ℤ) - (dimY : ℤ) ≤ (dZ : ℤ) - (dimZ : ℤ) :=
  rank_comparison_forces_e_le_proof dZ dimZ dY dimY rPi h1 h2

/-- Section 3.1 Equation (1) (projection increment inequality from Deligne strictness +
OpenAI Lemma 6.2): for a strict projection of complexified Hodge-filtered generic
Mumford--Tate Lie algebras along `A ⊆ B`, `0 ≤ d(A) - d(π A) ≤ d(B) - d(π B)` and
`d(A) ≤ d(B)`. Wired directly into Lemma 3.1 and Proposition 3.2. -/
theorem projection_increment_of_strict_hodge_proj {dA dB dπA dπB : ℕ}
    (H : HodgeStrictProjData dA dB dπA dπB) :
    dπA ≤ dA ∧ dπB ≤ dB ∧ dA ≤ dB ∧
      (dA : ℤ) - (dπA : ℤ) ≤ (dB : ℤ) - (dπB : ℤ) :=
  projection_increment_of_strict_hodge_proj_proof H

/-- Section 3.3 (graph subquotient drop monotonicity in Proposition 3.2): for a Hodge-strict
representation `ρ : g_H → g_V`, the graph subspaces `graphSubspace ρ` (on `W`) and
`graphSubspaceOn ρ g_H_Z` (on `Z`) inside `G_H × G_V` with product filtration `F0_H × F0_V`
have flag-orbit dimensions `dHW` and `dHZ` respectively (`d_{H⊕V} = d_H`), and Equation (1)
yields `0 ≤ d_H(Z) - d_V(Z) ≤ d_H(W) - d_V(W)`. Wired directly into Proposition 3.2. -/
theorem graph_hodge_subquotient_drop_mono {dHZ dHW dVZ dVW : ℕ}
    (H : HodgeGraphSubquotientData dHZ dHW dVZ dVW) :
    Module.finrank ℂ
      (graphSubspace H.ρ ⧸ ((H.F0_H.prod H.F0_V).comap (graphSubspace H.ρ).subtype)) = dHW ∧
    Module.finrank ℂ
      (graphSubspaceOn H.ρ H.g_H_Z ⧸
        ((H.F0_H.prod H.F0_V).comap (graphSubspaceOn H.ρ H.g_H_Z).subtype)) = dHZ ∧
    dVZ ≤ dHZ ∧ dVW ≤ dHW ∧
      (dHZ : ℤ) - (dVZ : ℤ) ≤ (dHW : ℤ) - (dVW : ℤ) :=
  graph_hodge_subquotient_drop_mono_proof H

/-- Section 3.1 (telescoping core of Lemma 3.1, with monotonicity `d(P_0) ≤ d(T_0)`):
summing `t + 1` strict increment gains over a parameter space of dimension at most `t`
forces `e(P_{t+1}) < e(T)`. -/
theorem incidence_telescoping_contradiction (t : ℕ)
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
      (dT (Fin.last (t + 1)) : ℤ) - (dimT (Fin.last (t + 1)) : ℤ) :=
  incidence_telescoping_contradiction_proof t dT dimT dP dimP h_dimT0 h_dimP0 h_d0_mono h_step

/-- Section 3.1 (open restriction): Relative closure embeds `O_e(U)` into `O_e(X)` and
satisfies `Σ(U) ≤ Σ(X)` for general locally closed inputs `U, X`. -/
theorem open_restriction_e_optimal_and_sigma_le (S : SubvarSpace) (U X : LocalClosedInput S)
    (R : OpenRestrictionData S U X) :
    (∀ Z, S.IsEOptimalIn U Z → S.IsEOptimalIn X (R.closureInX Z)) ∧
    S.sigmaEIn U ≤ S.sigmaEIn X :=
  open_restriction_e_optimal_and_sigma_le_proof S U X R

/-- Section 3.3 (subquotient dominance): If `d_H - d_V` is monotone under inclusion, then
every `e`-optimum for `V` is an `e`-optimum for `H`. -/
theorem subquotient_e_optimal_subset (S_V S_H : SubvarSpace)
    (toH : S_V.Subvar → S_H.Subvar) (fromH : S_H.Subvar → S_V.Subvar)
    (h_to_from : ∀ W, toH (fromH W) = W)
    (h_le : ∀ {Z W}, S_V.le Z W ↔ S_H.le (toH Z) (toH W))
    (h_rc : ∀ {Z X}, S_V.relClosedIn Z X ↔ S_H.relClosedIn (toH Z) (toH X))
    (h_dim : ∀ Z, S_H.dim (toH Z) = S_V.dim Z)
    (h_drop : ∀ {Z W}, S_V.le Z W →
      (S_H.d (toH Z) : ℤ) - (S_V.d Z : ℤ) ≤ (S_H.d (toH W) : ℤ) - (S_V.d W : ℤ))
    (X Z : S_V.Subvar) (hZ : S_V.IsEOptimal X Z) :
    S_H.IsEOptimal (toH X) (toH Z) :=
  subquotient_e_optimal_subset_proof S_V S_H toH fromH h_to_from h_le h_rc h_dim h_drop X Z hZ

/-- Section 4.1 (monodromy action model on `ℤ²`): The swap involution `(a, b) ↦ (b, a)`
has order 2, preserves `(1, 1)` and the symmetric bilinear pairing `a₁ b₂ + a₂ b₁`, yet is
not the identity. -/
theorem p1_times_p1_swap_monodromy :
    p1Swap.comp p1Swap = LinearMap.id ∧
    p1Swap (1, 1) = (1, 1) ∧
    (∀ u v : ℤ × ℤ, (p1Swap u).1 * (p1Swap v).2 + (p1Swap u).2 * (p1Swap v).1 =
      u.1 * v.2 + u.2 * v.1) ∧
    p1Swap ≠ LinearMap.id :=
  p1_times_p1_swap_monodromy_proof

/-- Section 4.4 (BKU numerical atypicality equivalence): The numerical inequality of
Baldi--Klingler--Ullmo Definition 2.2 is equivalent to `δ(Z) < δ(S)`. -/
theorem bku_numerical_atypical_iff_delta_lt (dS rS dZ rZ : ℕ) :
    (dS : ℤ) - (rZ : ℤ) < ((dS : ℤ) - (rS : ℤ)) + ((dS : ℤ) - (dZ : ℤ)) ↔
      (dZ : ℤ) - (rZ : ℤ) < (dS : ℤ) - (rS : ℤ) :=
  bku_numerical_atypical_iff_delta_lt_proof dS rS dZ rZ

/-- Section 4.5 (hyperplane-cutting induction in Lemma 4.5): Cutting a `b`-dimensional
germ `C` (`b ≥ 1`) with `dim (C ∩ E) < b` by `b - 1` general hyperplanes yields a
1-dimensional curve germ `Γ ⊆ C` with `dim (Γ ∩ E) = 0 < 1` (hence `¬ Γ ≤ E`). Wired
directly into Lemma 4.5. -/
theorem hyperplane_cut_to_curve_germ {α : Type*} (le : α → α → Prop) (dim : α → ℕ)
    (inter : α → α → α)
    (hle_refl : ∀ A, le A A)
    (hle_trans : ∀ {A B C}, le A B → le B C → le A C)
    (hinter_eq : ∀ {A B}, le A B → inter A B = A)
    (hcut : ∀ {C E}, 2 ≤ dim C → dim (inter C E) < dim C →
      ∃ C', le C' C ∧ dim C' = dim C - 1 ∧ dim (inter C' E) < dim C')
    {C E : α} (hdim : 1 ≤ dim C) (hdrop : dim (inter C E) < dim C) :
    ∃ Γ : α, le Γ C ∧ dim Γ = 1 ∧ dim (inter Γ E) = 0 ∧ ¬ le Γ E :=
  hyperplane_cut_to_curve_germ_proof le dim inter hle_refl hle_trans hinter_eq hcut hdim hdrop

/-- Section 4.5 (Grönwall horizontal ODE uniqueness in Lemma 4.5): Every `C^1` horizontal
arc `γ(t) = (u(t), v(t))` in a local chart with `v(0) = 0` whose velocity lies in a
Lipschitz frame tangent to `{v = 0}` stays in `{v = 0}` on `[0, T]`. Proved unconditionally
via Mathlib's `eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right` and wired directly into Lemma 4.5. -/
theorem horizontal_arc_stays_in_subdomain (A : HorizontalArcChartData) :
    ∀ t ∈ Set.Icc 0 A.T, A.v t = 0 :=
  horizontal_arc_stays_in_subdomain_proof A

/-- Section 4.5 (Hodge grading drop): If nonnegative grading codimensions over negative
degrees sum to at most the degree-`(-1)` drop, then every degree `i ≠ -1` has zero drop. -/
theorem hodge_grading_drop_forces_high_eq (s : Finset ℤ) (Δ : ℤ → ℕ)
    (hneg1 : (-1 : ℤ) ∈ s) (hsum : s.sum Δ ≤ Δ (-1)) :
    ∀ i ∈ s, i ≠ -1 → Δ i = 0 :=
  hodge_grading_drop_forces_high_eq_proof s Δ hneg1 hsum

/-- Section 4.5 (polarized Hodge-Hermitian splitting in Corollary 4.6): In a finite-dimensional
real Lie algebra with `RealGradedHodgeLieData`, definiteness of `(x, y) ↦ B(x, conj y)` on
`L^1` implies `L^1 ≤ K^1 ⊔ (K^⊥)^1` and `L^{-1} ≤ K^{-1} ⊔ (K^⊥)^{-1}`. Wired directly into
Corollary 4.6. -/
theorem hodge_piece_split_of_definite
    {L_R : Type*} [LieRing L_R] [LieAlgebra ℝ L_R] [Module.Finite ℝ L_R]
    (D : RealGradedHodgeLieData L_R)
    (hdef : ∀ x ∈ D.piece 1, x ≠ 0 → D.B x (complexConj x) ≠ 0) :
    D.piece 1 ≤ D.Kpiece 1 ⊔ D.Lpiece 1 ∧
    D.piece (-1) ≤ D.Kpiece (-1) ⊔ D.Lpiece (-1) :=
  hodge_piece_split_of_definite_proof D hdef

/-- Section 4.5 (real-simple direct Killing-orthogonal proof of BKU Proposition 7.5 in
Corollary 4.6): For a simple REAL Lie algebra `L_R` whose complexification `ℂ ⊗[ℝ] L_R`
carries a Hodge `ℤ`-grading of level at least 3 generated by `L^1 ∪ L^{-1}` with
conjugation-compatible nondegenerate symmetric invariant grade-orthogonal form `B`, if
`L^{±1} ⊆ K^{±1} + (K^⊥)^{±1}`, then the `ℂ`-subalgebra `K` generated by `⨁_{|i| ≥ 2} L^i`
equals all of `ℂ ⊗[ℝ] L_R`. Uses real simplicity of `L_R` directly via complex conjugation
descent of ideals. Wired directly into Corollary 4.6. -/
theorem graded_simple_lie_generated_by_high_degrees
    {L_R : Type*} [LieRing L_R] [LieAlgebra ℝ L_R]
    [LieAlgebra.IsSimple ℝ L_R]
    (D : RealGradedHodgeLieData L_R)
    (hsplit_pos : D.piece 1 ≤ D.Kpiece 1 ⊔ D.Lpiece 1)
    (hsplit_neg : D.piece (-1) ≤ D.Kpiece (-1) ⊔ D.Lpiece (-1)) :
    D.highDegSubalgebra = ⊤ :=
  graded_simple_lie_generated_by_high_degrees_proof D hsplit_pos hsplit_neg

/-- Section 4.5 (descending ideal chain stabilization, scalar extension, and rational
simple factor descent in Corollary 4.6): For a finite-dimensional simple Lie algebra `L`
over a field `k`, a `k`-subspace `A ⊆ L`, and a field extension `E/k` with a nonzero
`E`-ideal `I_E ⊆ E ⊗_k A` of `E ⊗_k L`, there exists `N` such that `descendingIdealChain A N`
stabilizes (`= descendingIdealChain A (N + 1)`), is a `k`-ideal of `L` inside `A` whose
`E`-span contains `I_E`, and forces `A = ⊤`. Wired directly into Corollary 4.6. -/
theorem descending_ideal_chain_captures_simple_factor
    {k E L : Type*} [Field k] [Field E] [Algebra k E]
    [LieRing L] [LieAlgebra k L] [Module.Finite k L]
    [LieAlgebra.IsSimple k L]
    (A : Submodule k L)
    (I_E : LieIdeal E (E ⊗[k] L))
    (hI_ne : I_E ≠ ⊥)
    (hI_le : (I_E : Submodule E (E ⊗[k] L)) ≤
      Submodule.span E (Set.range (fun a : A => (1 : E) ⊗ₜ[k] (a : L)))) :
    (∃ N : ℕ, descendingIdealChain A (N + 1) = descendingIdealChain A N ∧
      (I_E : Submodule E (E ⊗[k] L)) ≤
        Submodule.span E (Set.range (fun a : descendingIdealChain A N => (1 : E) ⊗ₜ[k] (a : L)))) ∧
    A = ⊤ :=
  descending_ideal_chain_captures_simple_factor_proof A I_E hI_ne hI_le

/-- Non-vacuity check: The five named geometric interface structures (`ArithmeticInput`,
`IncidenceFamily`, `UniformGeometricSystem`, `PeriodQuotientSystem`, `GeometricVHSSystem`)
each have a concrete inhabited instance (establishing consistency of those five abstract
interfaces; not a verification of applicability to arbitrary geometric variations). -/
theorem interfaces_nonvacuous :
    (∃ S : SubvarSpace, ∃ X : LocalClosedInput S, Nonempty (ArithmeticInput S X)) ∧
    (∃ S : SubvarSpace, ∃ t : ℕ, ∃ R : Fin (t + 2) → SubvarSpace,
      ∃ R_in : LocalClosedInput (R (Fin.last (t + 1))), Nonempty (IncidenceFamily S t R R_in)) ∧
    (∃ S : SubvarSpace, Nonempty (UniformGeometricSystem S)) ∧
    (∃ S : SubvarSpace, Nonempty (PeriodQuotientSystem S)) ∧
    (∃ S : SubvarSpace, Nonempty (GeometricVHSSystem S)) :=
  interfaces_nonvacuous_proof

end GeometricHodgeZP
