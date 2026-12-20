-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.DefectAndOptima
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Fin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace GeometricHodgeZP

open scoped BigOperators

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

/-- Tangent-space & gap-lift data for a given internal `e`-optimum `Z_int` in Section 2.3
(OpenAI Theorem 7.6(ii), Lemmas 6.1--6.3, 7.2--7.5, 8.2--8.3, 10.1--10.4; Hamm--Lê
Theorem 1.1.3(ii)).

This structure is satisfiable and contains no contradiction of its own: it supplies a low
enlargement `Y_int ⊇ Z_int` in `X_int` together with the finite-dimensional tangent-space
linear maps `(dπ_q, diff, Ω_q, baseProj)` at the smooth gap point `q` on `T_q T` (valid for
both `s = 0` and `s > 0`), after residue-to-characteristic-zero lifting of `s = dim Z_int`
vectors in `ker Ω_q`. -/
structure GapLiftData (S_int : SubvarSpace) (X_int : LocalClosedInput S_int)
    (IsLow : S_int.Subvar → Prop) (Z_int : S_int.Subvar) where
  /-- Irreducible low enlargement `Y_int ⊇ Z_int` in `X_int` (from the gap lift `q` of
  OpenAI Theorem 7.6(ii)). -/
  Y_int : S_int.Subvar
  Y_int_rc : Y_int ∈ X_int.relClosed
  Z_le_Y : S_int.le Z_int Y_int
  Y_int_low : IsLow Y_int
  /-- Field and finite-dimensional tangent-space linear algebra at the smooth gap point `q`
  of `T` (`s = dim Z_int`, valid for `s = 0` as well as `s > 0`). -/
  k : Type
  [kField : Field k]
  TqT : Type
  [TqTAdd : AddCommGroup TqT]
  [TqTMod : Module k TqT]
  [TqTFin : Module.Finite k TqT]
  V : Type
  [VAdd : AddCommGroup V]
  [VMod : Module k V]
  [VFin : Module.Finite k V]
  W : Type
  [WAdd : AddCommGroup W]
  [WMod : Module k W]
  [WFin : Module.Finite k W]
  U : Type
  [UAdd : AddCommGroup U]
  [UMod : Module k U]
  [UFin : Module.Finite k U]
  B_conn : Type
  [BAdd : AddCommGroup B_conn]
  [BMod : Module k B_conn]
  dπ_q : TqT →ₗ[k] V
  diff : V →ₗ[k] W
  Ω_q : TqT →ₗ[k] B_conn
  baseProj : V →ₗ[k] U
  /-- Differentiation of `σ⁻¹ F_dR`: `ker Ω_q ⊆ ker (diff ∘ dπ_q)`. -/
  ker_Ω_le : LinearMap.ker Ω_q ≤ LinearMap.ker (diff.comp dπ_q)
  /-- `s = dim Z_int` tangent vectors in `ker Ω_q` whose base projections are linearly
  independent (lifted from the residue field at the gap point `q` via unit minors;
  vacuous when `s = 0`). -/
  sampleVecs : Fin (S_int.dim Z_int) → TqT
  sampleVecs_ker_Ω : ∀ i, Ω_q (sampleVecs i) = 0
  sampleVecs_base_indep : LinearIndependent k (fun i => baseProj (dπ_q (sampleVecs i)))
  /-- OpenAI Theorem 7.6(ii), (7.3) + Lemma 6.2: `rank (diff ∘ dπ_q) = d(Y_int)`. -/
  diff_rank_eq_dY : Module.finrank k (LinearMap.range (diff.comp dπ_q)) = S_int.d Y_int
  /-- Low flag-orbit equations of `M_Z` (OpenAI Lemmas 6.2 & 7.2) + generic rank at smooth `q`:
  `rank(dπ_q) ≤ dim π(T) ≤ dim Y_int + d(Z_int)`. -/
  dπ_rank_le : Module.finrank k (LinearMap.range dπ_q) ≤ S_int.dim Y_int + S_int.d Z_int

attribute [instance]
  GapLiftData.kField
  GapLiftData.TqTAdd GapLiftData.TqTMod GapLiftData.TqTFin
  GapLiftData.VAdd GapLiftData.VMod GapLiftData.VFin
  GapLiftData.WAdd GapLiftData.WMod GapLiftData.WFin
  GapLiftData.UAdd GapLiftData.UMod GapLiftData.UFin
  GapLiftData.BAdd GapLiftData.BMod

/-- Explicit inputs for Proposition 2.1 (Section 2): finiteness and `Q̄`-descent of `e`-optima
on a general (possibly empty or reducible) locally closed input `X ⊂ S` over `Q̄` for a direct
sum of geometric cohomology variations over `Q̄`.

External mathematical inputs recorded explicitly as fields:
- Cattani--Deligne--Kaplan (1995, Theorem 1.1): finiteness and algebraicity of bounded-norm
  integral Hodge loci over `S_ℂ`, indexed by countably many tensor constructions and norm bounds.
- Goel (2026, Hexagon 2612.01812v2, Theorem 1.2): `Aut(ℂ/Q̄)`-transport of rational Hodge
  tensors, giving Galois invariance of pointwise `d({z})`, combined with the pointwise maximum
  formula `d(Z) = max_{z ∈ Z(ℂ)} d({z})` and Chow-point algebraicity from countable orbits.
- OpenAI (December 11, 2026 preprint, Theorem 7.6, Lemmas 6.1--6.3, 7.2--7.5, 8.2--8.3,
  10.1--10.4) and Hamm--Lê (1985, Theorem 1.1.3(ii)): finite-precision comparison and
  ultrapower sampling on a connected finite étale level-4 cover (via `GapLiftData`). -/
structure ArithmeticInput (S : SubvarSpace) (X : LocalClosedInput S) where
  /-- Predicate that a subvariety of `X_ℂ` descends to `Q̄`. -/
  DefinedOverQbar : S.Subvar → Prop
  /-- Countable index set of polarizable weight-zero tensor constructions and norm bounds
  (CDK 1995 Theorem 1.1). -/
  CdkIndex : Type
  [cdkCountable : Countable CdkIndex]
  /-- Finite set of irreducible closed images in `X_ℂ` for each CDK index. -/
  cdkFamily : CdkIndex → Finset S.Subvar
  /-- Every `e`-optimum `Z` lifts to an irreducible component `W` of a bounded-norm Hodge locus
  with the same generic flag-orbit dimension `d(W) = d(Z)` (Section 2.1, CDK Theorem 1.1). -/
  cdk_lift : ∀ Z, S.IsEOptimalIn X Z →
    ∃ idx : CdkIndex, ∃ W ∈ cdkFamily idx, W ∈ X.relClosed ∧ S.le Z W ∧ S.d W = S.d Z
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
  /-- Connected finite étale level-4 cover over `Q̄` (OpenAI Lemma 6.3, Section 2.2--2.3),
  with full preimage container `X_level` and `Q̄`-descent on the level cover itself. -/
  S_level : SubvarSpace
  X_level : LocalClosedInput S_level
  DefinedOverQbarLevel : S_level.Subvar → Prop
  /-- Descent applies equally on the finite étale cover over `Q̄` (Section 2.3): every
  `e`-optimum of `X_level` descends to `Q̄` once optima downstairs descend. -/
  level_descent_of_base :
    (∀ Z, S.IsEOptimalIn X Z → DefinedOverQbar Z) →
    ∀ Z', S_level.IsEOptimalIn X_level Z' → DefinedOverQbarLevel Z'
  push : S_level.Subvar → S.Subvar
  lift_exists : ∀ Z, Z ∈ X.relClosed →
    ∃ Z', Z' ∈ X_level.relClosed ∧ push Z' = Z ∧
      S_level.dim Z' = S.dim Z ∧ S_level.d Z' = S.d Z
  push_relClosed : ∀ {W'}, W' ∈ X_level.relClosed → push W' ∈ X.relClosed
  push_mono : ∀ {Z' W'}, Z' ∈ X_level.relClosed → W' ∈ X_level.relClosed →
    S_level.le Z' W' → S.le (push Z') (push W')
  push_dim : ∀ {Z'}, Z' ∈ X_level.relClosed → S_level.dim Z' = S.dim (push Z')
  push_d : ∀ {Z'}, Z' ∈ X_level.relClosed → S_level.d Z' = S.d (push Z')
  /-- Separated Section 2.3 ultrapower environment on the level cover:
  (1) Northcott on an infinite family of `Q̄`-optima on `X_level` supplies an internal
      `e`-optimum `Z_int` whose complexity `u = max(B, H)` is unbounded (`¬ (B_low ∧ H_low)`);
  (2) OpenAI Theorem 7.6(ii) + Lemmas 8.2--8.3 supply satisfiable `GapLiftData` for `Z_int`;
  (3) Low complexity of `Z_int` separately gives `B ≤ u^{o(1)}` (Chow/closure bounds) and
      `H ≤ u^{o(1)}` (OpenAI Theorem 7.6(i)). -/
  S_int : SubvarSpace
  X_int : LocalClosedInput S_int
  IsLow : S_int.Subvar → Prop
  B_low : S_int.Subvar → Prop
  H_low : S_int.Subvar → Prop
  unbounded_optimizer_of_infinite :
    (S_level.eOptimaIn X_level).Infinite →
    (∀ Z', S_level.IsEOptimalIn X_level Z' → DefinedOverQbarLevel Z') →
    ∃ Z_int : S_int.Subvar, S_int.IsEOptimalIn X_int Z_int ∧ ¬ (B_low Z_int ∧ H_low Z_int)
  gap_lift_exists :
    ∀ Z_int : S_int.Subvar, S_int.IsEOptimalIn X_int Z_int →
      Nonempty (GapLiftData S_int X_int IsLow Z_int)
  low_implies_B_low : ∀ Z_int : S_int.Subvar, IsLow Z_int → B_low Z_int
  low_implies_H_low : ∀ Z_int : S_int.Subvar, IsLow Z_int → H_low Z_int

attribute [instance] ArithmeticInput.cdkCountable ArithmeticInput.galGroup

/-- Explicit inputs for Lemma 3.1 (Section 3.1, "One section for a whole fiber"):
a quasi-projective parameter space `B` of dimension `t` with constant variation (allowing
positive flag-orbit dimension via monotonicity `d(P_0) ≤ d(T_0)`), a relatively closed
family `Y ⊂ B × S`, a possibly empty or reducible complex fiber `Y_b : LocalClosedInput S`,
and the repeated fiber products `R_0, ..., R_{t+1}` with general closed container
`R_last_input : LocalClosedInput (R (Fin.last (t + 1)))`. -/
structure IncidenceFamily (S : SubvarSpace) (t : ℕ) (R : Fin (t + 2) → SubvarSpace)
    (R_last_input : LocalClosedInput (R (Fin.last (t + 1)))) where
  /-- The complex fiber `Y_b ⊆ S` (possibly empty or reducible). -/
  Yb : LocalClosedInput S
  /-- Every subvariety of `R 0 = B` has dimension at most `t`. -/
  dim_R0_le : ∀ W : (R 0).Subvar, (R 0).dim W ≤ t
  /-- Iterated prefix projections `T ↦ T_i` from `R_{t+1}` to `R_i`. -/
  projIter : ∀ (i : Fin (t + 2)), (R (Fin.last (t + 1))).Subvar → (R i).Subvar
  projIter_last : ∀ T, projIter (Fin.last (t + 1)) T = T
  /-- Ambient tuple types over `b` for `0 ≤ i ≤ t + 1` (with arbitrary extension outside
  admissible fiber choices, so `stepPt` remains total even when `Yb` is empty). -/
  Pt : Fin (t + 2) → Type
  /-- Initial point `b_0 = b ∈ R_0`. -/
  initPt : Pt 0
  /-- Extending a tuple at stage `i` by a chosen point (jointly very general on admissible
  `Z ∈ Yb.relClosed`; extended arbitrarily otherwise). -/
  stepPt : ∀ (i : Fin (t + 1)), Pt i.castSucc → S.Subvar → Pt i.succ
  /-- Distinct irreducible components of the last-coordinate fiber `T_{i+1}(z)` in `Y_b`. -/
  fiberComps : ∀ (i : Fin (t + 1)), (R (Fin.last (t + 1))).Subvar → Pt i.castSucc → Finset S.Subvar
  /-- Segre projection and hyperplane-section degree bound (Section 3.1): the sum of degrees
  of the distinct components of `T_{i+1}(z)` is at most `deg T`. -/
  segre_fiber_deg_bound : ∀ (i : Fin (t + 1)) (T : (R (Fin.last (t + 1))).Subvar) (z : Pt i.castSucc),
    (fiberComps i T z).sum S.deg ≤ (R (Fin.last (t + 1))).deg T
  /-- Product subvarieties `P_i = {b} × Z_1 × ... × Z_i ⊆ R_i` attached to admissible
  sequences `seq : Fin (t + 1) → S.Subvar` of relatively closed subvarieties of `Y_b`. -/
  prodSubvar : (Fin (t + 1) → S.Subvar) → ∀ i : Fin (t + 2), (R i).Subvar
  prod_relClosed_last : ∀ seq, (∀ i, seq i ∈ Yb.relClosed) →
    prodSubvar seq (Fin.last (t + 1)) ∈ R_last_input.relClosed
  prod_dim_zero : ∀ seq, (∀ i, seq i ∈ Yb.relClosed) →
    (R 0).dim (prodSubvar seq 0) = 0
  prod_dim_succ : ∀ seq, (∀ i, seq i ∈ Yb.relClosed) → ∀ i : Fin (t + 1),
    (R i.succ).dim (prodSubvar seq i.succ) =
      (R i.castSucc).dim (prodSubvar seq i.castSucc) + S.dim (seq i)
  /-- Prefix inclusion on `R_0`: if `P_{t+1} ⊆ T`, then `P_0 ⊆ T_0` (yielding `d(P_0) ≤ d(T_0)`
  by monotonicity of `d`, with no zero-orbit assumption on `B`). -/
  proj_zero_mono : ∀ seq T,
    (∀ i, seq i ∈ Yb.relClosed) →
    (R (Fin.last (t + 1))).le (prodSubvar seq (Fin.last (t + 1))) T →
    (R 0).le (prodSubvar seq 0) (projIter 0 T)
  /-- Existence of a component `W_i` of `T_{i+1}(b_i)` containing `seq i`, satisfying the fiber
  dimension bound and the double projection-increment inequality (1) from OpenAI Lemma 6.2. -/
  fiber_component_step :
    ∀ (seq : Fin (t + 1) → S.Subvar) (T : (R (Fin.last (t + 1))).Subvar)
      (pts : ∀ j : Fin (t + 2), Pt j),
      (∀ i, S.IsEOptimalIn Yb (seq i)) →
      pts 0 = initPt →
      (∀ i : Fin (t + 1), pts i.succ = stepPt i (pts i.castSucc) (seq i)) →
      T ∈ R_last_input.relClosed →
      (R (Fin.last (t + 1))).le (prodSubvar seq (Fin.last (t + 1))) T →
      ∀ i : Fin (t + 1),
        ∃ W ∈ fiberComps i T (pts i.castSucc),
          W ∈ Yb.relClosed ∧
          S.le (seq i) W ∧
          (R i.succ).dim (projIter i.succ T) ≤
            (R i.castSucc).dim (projIter i.castSucc T) + S.dim W ∧
          ((R i.succ).d (projIter i.succ T) : ℤ) -
            ((R i.castSucc).d (projIter i.castSucc T) : ℤ) -
            (((R i.succ).d (prodSubvar seq i.succ) : ℤ) -
              ((R i.castSucc).d (prodSubvar seq i.castSucc) : ℤ)) ≥
            (S.d W : ℤ) - (S.d (seq i) : ℤ)

/-- Explicit inputs for Proposition 3.2 (Sections 3.2--3.3): uniform total degree bound on
`e`-optima for arbitrary complex inputs and geometric subquotients of tensor constructions
on a fixed target space `S_V`. -/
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
  /-- Subquotient increment monotonicity (Section 3.3, proof of Proposition 3.2):
  `d_H(Z) - d_V(Z) ≤ d_H(W) - d_V(W)` whenever `Z ⊆ W`. -/
  subquotient_drop_mono : ∀ {Z W}, S_V.le Z W →
    (S_H.d (toH Z) : ℤ) - (S_V.d Z : ℤ) ≤ (S_H.d (toH W) : ℤ) - (S_V.d W : ℤ)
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

Separates:
- local analytic germs, defining equation systems, horizontal arcs, ODE uniqueness, and the
  general analytic dimension theorem (used to derive Lemmas 4.2 and 4.5 without assuming them);
- per-rational-simple-factor Hodge level `≥ 3` (BKU Definitions 4.13 and 4.15), real-factor
  containment, rational-factor descent, and monodromy orbit containment (used to derive
  Corollary 4.6 without skipping the factor structure). -/
structure PeriodQuotientSystem (S : SubvarSpace) where
  /-- Uniform total-degree bound on `e`-optima (supplied by Proposition 3.2). -/
  uniformBound : UniformGeometricSystem S
  /-- Period-fiber comparison input on general locally closed inputs `X : LocalClosedInput S`
  (Lemma 4.1, BBT Theorem 1.1 + OpenAI Lemma 6.2 + fiber dimension theorem):
  for relatively closed `Z ⊆ T` in `X`, either there is a strict component `W` of
  `T ∩ p⁻¹(overline{p(Z)})` containing `Z` with `r(W) = r(Z)` and `d(W) = d(Z)`, or the
  fiber germ of `p|_T` coincides with that of `p|_Z` at a general point of `Z`, giving
  `f(Z) ≥ f(T)`. -/
  period_fiber_dichotomy : ∀ (X : LocalClosedInput S) (Z T : S.Subvar),
    Z ∈ X.relClosed → T ∈ X.relClosed → S.le Z T →
    (∃ W, W ∈ X.relClosed ∧ S.le Z W ∧ S.le W T ∧ Z ≠ W ∧ S.r W = S.r Z ∧ S.d W = S.d Z) ∨
      S.fiberDim T ≤ S.fiberDim Z
  /-- Local analytic germs at a very general smooth point of a special subvariety `Z`. -/
  LocalGerm : S.Subvar → Type
  germOf : ∀ (Z : S.Subvar), S.Subvar → LocalGerm Z
  germLe : ∀ {Z : S.Subvar}, LocalGerm Z → LocalGerm Z → Prop
  germDim : ∀ {Z : S.Subvar}, LocalGerm Z → ℕ
  germLe_trans : ∀ {Z} {A B C : LocalGerm Z}, germLe A B → germLe B C → germLe A C
  germDim_mono : ∀ {Z} {A B : LocalGerm Z}, germLe A B → germDim A ≤ germDim B
  germDim_of : ∀ (Z U : S.Subvar), S.le Z U → germDim (germOf Z U) = S.dim U
  /-- Relation `CutOutByEqs branch zeroGerm k`: `zeroGerm` is the common zero-locus germ of
  `k` holomorphic defining functions on an analytic branch `branch`. -/
  CutOutByEqs : ∀ {Z : S.Subvar}, LocalGerm Z → LocalGerm Z → ℕ → Prop
  /-- General local analytic dimension theorem (Krull / Remmert--Stein): cutting an analytic
  branch of dimension `dim branch` by `k` holomorphic equations leaves a zero germ of
  dimension at least `dim branch - k`. -/
  analytic_dim_thm : ∀ {Z : S.Subvar} {branch zeroGerm : LocalGerm Z} {k : ℕ},
    CutOutByEqs branch zeroGerm k → germDim branch ≤ germDim zeroGerm + k
  /-- Local preimage germ of the Mumford--Tate domain `D_Z` at a very general smooth point
  of `Z`. -/
  preimageDomainGerm : ∀ Z : S.Subvar, LocalGerm Z
  /-- CDK Theorem 1.1 + specialness (Section 4.3): the local preimage of `D_Z` at a very
  general smooth point of a special `Z` has reduced germ contained in `Z`. -/
  special_preimage_germ_le : ∀ {Z : S.Subvar}, S.IsSpecial Z →
    germLe (preimageDomainGerm Z) (germOf Z Z)
  /-- Lemma 4.2 local defining system: for special `Z` and closed irreducible `U ⊇ Z`,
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
  /-- Lemma 4.5 horizontal defining system and arc test: for special `Z`, pulling back the
  `h(S) - h(Z)` local defining functions of `D_Z` with independent differentials on `H`
  produces a zero germ `horizZeroGerm Z` on `S` cut out by `h(S) - h(Z)` equations. -/
  horizZeroGerm : ∀ Z : S.Subvar, LocalGerm Z
  horiz_cut_out : ∀ {Z : S.Subvar}, S.IsSpecial Z →
    CutOutByEqs (germOf Z S.ambient) (horizZeroGerm Z) (h S.ambient - h Z)
  /-- Type of holomorphic horizontal arcs through `z ∈ Z` lying in the horizontal zero locus. -/
  HorizArc : S.Subvar → Type
  escapesDomain : ∀ {Z : S.Subvar}, HorizArc Z → Prop
  /-- Griffiths transversality + hyperplane cutting (Lemma 4.5): if `horizZeroGerm Z` were
  not contained in `preimageDomainGerm Z`, cutting an escaping component by `b - 1` general
  hyperplanes and normalizing a branch yields a horizontal arc escaping `D_Z`. -/
  escaping_arc_of_not_le : ∀ {Z : S.Subvar}, S.IsSpecial Z →
    ¬ germLe (horizZeroGerm Z) (preimageDomainGerm Z) →
    ∃ arc : HorizArc Z, escapesDomain arc
  /-- ODE uniqueness for horizontal arcs tangent to `D_Z` along `D_Z` (Lemma 4.5):
  no horizontal holomorphic arc in `N` starting on `D_Z` can escape `D_Z`. -/
  horizontal_ode_uniqueness : ∀ {Z : S.Subvar}, S.IsSpecial Z →
    ∀ arc : HorizArc Z, ¬ escapesDomain arc
  /-- Finite set of negative Hodge degrees (`i < 0`) of `g_ℂ`, containing `-1`. -/
  negDegrees : Finset ℤ
  negOne_mem : (-1 : ℤ) ∈ negDegrees
  /-- Nonnegative grading codimension `Δ(Z, i) = dim g^i - dim g_Z^i` in degree `i < 0`. -/
  gradeDrop : S.Subvar → ℤ → ℕ
  gradeDrop_negOne : ∀ Z, S.IsSpecial Z → gradeDrop Z (-1) = h S.ambient - h Z
  gradeDrop_sum : ∀ Z, S.IsSpecial Z →
    negDegrees.sum (fun i => gradeDrop Z i) = S.d S.ambient - S.d Z
  /-- Rational simple factors of the connected algebraic monodromy Lie algebra `h`
  (BKU Sections 4.2, 4.6; no global simplicity assumption). -/
  RatSimpleFactor : Type
  /-- Simple real factors of each rational simple factor `q`. -/
  RealSimpleFactor : RatSimpleFactor → Type
  /-- Hodge level of each simple real factor (BKU Definitions 4.13 and 4.15). -/
  realLevel : ∀ q : RatSimpleFactor, RealSimpleFactor q → ℕ
  /-- Predicate `l ⊆ g_{Z,ℝ}` for a simple real factor `r` of `q`. -/
  realFactorContained : S.Subvar → ∀ q : RatSimpleFactor, RealSimpleFactor q → Prop
  /-- Predicate `s ⊆ g_Z` for a rational simple factor `q` of `h`. -/
  ratFactorContained : S.Subvar → RatSimpleFactor → Prop
  /-- Real-factor containment at level `≥ 3` (BKU Propositions 7.4--7.5; direct real-simple
  Killing-orthogonal proof formalized unconditionally in `LieAlgebraCore`): when `g_Z`
  retains all pieces of degree `|i| ≥ 2` and a real factor `r` has level `≥ 3`, `l ⊆ g_{Z,ℝ}`. -/
  real_factor_contained_of_high_eq : ∀ Z q r,
    S.IsSpecial Z → 3 ≤ realLevel q r →
    (∀ i ∈ negDegrees, i ≠ -1 → gradeDrop Z i = 0) →
    realFactorContained Z q r
  /-- Rational simplicity descent (Corollary 4.6; descending ideal chain formalized
  unconditionally in `LieAlgebraCore`): containing a nonzero real simple factor `l` of `q_ℝ`
  forces `g_Z` to contain the entire rational simple factor `q`. -/
  rat_factor_contained_of_real : ∀ Z q r,
    S.IsSpecial Z → realFactorContained Z q r → ratFactorContained Z q
  /-- Monodromy orbit containment (BKU Section 4.4): if `g_Z` contains every rational simple
  factor of `h`, then `H ⊆ G_Z` and the lifted period image lies in `D_Z`, forcing `Z = S`. -/
  monodromy_orbit_forces_ambient : ∀ Z, S.IsSpecial Z →
    (∀ q : RatSimpleFactor, ratFactorContained Z q) → Z = S.ambient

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
to a base with a fixed admissible period quotient (`PeriodQuotientSystem`).

Uses the full inverse image container `preimageInput X : LocalClosedInput coverBase`
(Section 4.6) so enlargement lifting holds even for singular inputs `X`, and restricts
generic Mumford--Tate group comparison to nested inclusions in compatible local markings. -/
structure GeometricVHSSystem (S : SubvarSpace) where
  /-- Uniform `e`-optima degree bound directly in the original embedding of `S`. -/
  uniformS : UniformGeometricSystem S
  /-- Connected finite étale cover `S'` (possibly identity) admitting a fixed admissible
  period quotient (Section 4.1 & 4.6, OpenAI Lemma 6.3). -/
  coverBase : SubvarSpace
  cover : PeriodQuotientSystem coverBase
  /-- Finite étale covering map `ν : S' → S` on relatively closed subvarieties of full
  preimages (all inclusion, dimension, orbit-dimension, period-rank, and compatible-marking
  group laws are restricted to relatively closed objects in a common full preimage). -/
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
