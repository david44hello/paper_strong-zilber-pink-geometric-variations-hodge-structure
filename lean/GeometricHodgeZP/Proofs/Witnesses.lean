-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GeometricHodgeZP.Defs.GeometricInterfaces
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Basic

@[expose] public section

namespace GeometricHodgeZP

/-- Minimal concrete `SubvarSpace` modeling a single smooth point with constant trivial
Hodge structure (`dim = 0`, `d = 0`, `r = 0`, `deg = 1`). -/
def pointSubvarSpace : SubvarSpace where
  Subvar := Unit
  ambient := ()
  le _ _ := True
  relClosedIn _ _ := True
  dim _ := 0
  d _ := 0
  r _ := 0
  deg _ := 1
  MTGroup := Unit
  mtGroup _ := ()
  le_refl _ := trivial
  le_trans _ _ := trivial
  le_antisymm _ _ := rfl
  le_ambient _ := trivial
  relClosedIn_le _ := trivial
  relClosedIn_refl _ := trivial
  relClosedIn_trans _ _ := trivial
  relClosedIn_of_le _ _ _ := trivial
  dim_mono _ := le_rfl
  dim_lt_of_relClosed_ne _ hne := (hne rfl).elim
  d_mono _ := le_rfl
  r_mono _ := le_rfl
  r_le_dim _ := le_rfl
  deg_pos _ := Nat.one_pos
  mtGroup_eq_imp_d_eq _ := rfl

/-- Concrete inhabited witness for `ArithmeticInput`. -/
def pointArithmeticInput : ArithmeticInput pointSubvarSpace pointSubvarSpace.ambientInput where
  DefinedOverQbar _ := True
  CdkIndex := Unit
  cdkFamily _ := {()}
  cdk_lift _ _ := ⟨(), (), Finset.mem_singleton_self (), trivial, trivial, rfl⟩
  Galois := Unit
  galGroup :=
    { mul := fun _ _ => ()
      mul_assoc := fun _ _ _ => rfl
      one := ()
      one_mul := fun _ => rfl
      mul_one := fun _ => rfl
      inv := fun _ => ()
      inv_mul_cancel := fun _ => rfl }
  galAct _ _ := ()
  gal_preserves_relClosed _ _ _ := trivial
  gal_preserves_le _ _ _ _ := trivial
  gal_inv _ _ := rfl
  gal_preserves_dim _ _ := rfl
  Pt := Unit
  memPt _ _ := True
  dPt _ := 0
  galPt _ _ := ()
  galPt_mem _ _ _ := Iff.rfl
  galPt_dPt _ _ := rfl
  d_ge_dPt _ _ _ := le_rfl
  d_attained _ := ⟨(), trivial, rfl⟩
  definedOverQbar_of_countable_orbit _ _ := trivial
  S_level := pointSubvarSpace
  X_level := pointSubvarSpace.ambientInput
  DefinedOverQbarLevel _ := True
  level_descent_of_base _ _ _ := trivial
  push _ := ()
  lift_exists _ _ := ⟨(), trivial, rfl, rfl, rfl⟩
  push_relClosed _ := trivial
  push_mono _ _ _ := trivial
  push_dim _ := rfl
  push_d _ := rfl
  S_int := pointSubvarSpace
  X_int := pointSubvarSpace.ambientInput
  IsLow _ := True
  B_low _ := True
  H_low _ := True
  unbounded_optimizer_of_infinite hInf _ :=
    (hInf ((Set.finite_singleton ()).subset (fun x _ => by cases x; rfl))).elim
  gap_lift_exists _ _ :=
    ⟨{ Y_int := ()
       Y_int_rc := trivial
       Z_le_Y := trivial
       Y_int_low := trivial
       k := ℝ
       TqT := PUnit
       V := PUnit
       W := PUnit
       U := PUnit
       B_conn := PUnit
       dπ_q := 0
       diff := 0
       Ω_q := 0
       baseProj := 0
       ker_Ω_le := by simp
       sampleVecs := fun i => Fin.elim0 i
       sampleVecs_ker_Ω := fun i => Fin.elim0 i
       sampleVecs_base_indep := by
         change LinearIndependent ℝ (fun _ : Fin 0 => (PUnit.unit : PUnit))
         exact linearIndependent_empty_type
       diff_rank_eq_dY := by simp [pointSubvarSpace]
       dπ_rank_le := by simp [pointSubvarSpace] }⟩
  low_implies_B_low _ _ := trivial
  low_implies_H_low _ _ := trivial

/-- Concrete inhabited witness for `IncidenceFamily`. -/
def pointIncidenceFamily :
    IncidenceFamily pointSubvarSpace 0 (fun _ => pointSubvarSpace) pointSubvarSpace.ambientInput where
  Yb := pointSubvarSpace.ambientInput
  dim_R0_le _ := le_rfl
  projIter _ _ := ()
  projIter_last _ := rfl
  Pt _ := Unit
  initPt := ()
  stepPt _ _ _ := ()
  fiberComps _ _ _ := {()}
  segre_fiber_deg_bound _ _ _ := by
    change ({()} : Finset Unit).sum (fun _ => 1) ≤ 1
    simp
  prodSubvar _ _ := ()
  prod_relClosed_last _ _ := trivial
  prod_dim_zero _ _ := rfl
  prod_dim_succ _ _ _ := rfl
  proj_zero_mono _ _ _ _ := trivial
  fiber_component_step _ _ _ _ _ _ _ _ _ :=
    ⟨(), Finset.mem_singleton_self (), trivial, trivial, le_rfl, by simp [pointSubvarSpace]⟩

/-- Concrete inhabited witness for `OpenRestrictionData`. -/
def pointOpenRestriction :
    OpenRestrictionData pointSubvarSpace pointSubvarSpace.ambientInput pointSubvarSpace.ambientInput where
  closureInX _ := ()
  restrictToU _ := ()
  closure_relClosed _ := trivial
  closure_le _ := trivial
  closure_mono _ _ _ := trivial
  closure_injective _ _ _ := rfl
  closure_dim _ := rfl
  closure_d _ := rfl
  closure_deg _ := rfl
  restrict_relClosed _ _ _ := trivial
  restrict_le _ _ _ := trivial
  restrict_dim _ _ _ := rfl
  restrict_d _ _ _ := rfl
  restrict_ne _ _ _ hne := (hne rfl).elim

/-- Concrete inhabited witness for `UniformGeometricSystem`. -/
def pointUniformSystem : UniformGeometricSystem pointSubvarSpace where
  S_H := pointSubvarSpace
  toH _ := ()
  fromH _ := ()
  toH_fromH _ := rfl
  fromH_toH _ := rfl
  toH_le := Iff.rfl
  toH_relClosed := Iff.rfl
  toH_dim _ := rfl
  toH_deg _ := rfl
  subquotient_drop_mono _ := le_rfl
  S_arith := pointSubvarSpace
  spread _ := ()
  spread_inj _ _ _ := rfl
  spread_le _ := trivial
  spread_relClosed _ := trivial
  spread_unlift _ := ⟨(), trivial, rfl⟩
  spread_dim _ := rfl
  spread_d _ := rfl
  spread_deg _ := rfl
  univT _ := 0
  univR _ _ := pointSubvarSpace
  univInput _ := pointSubvarSpace.ambientInput
  univArith _ := pointArithmeticInput
  univ_fiber_cover _ _ _ := ⟨pointIncidenceFamily, ⟨pointOpenRestriction⟩⟩

/-- Concrete inhabited witness for `ClosedAlgSubset` (empty singular locus on a point). -/
def emptyClosedSubset : ClosedAlgSubset pointSubvarSpace where
  mem := ∅
  components := ∅
  mem_isClosed h := h.elim
  mem_downward h _ _ := h.elim
  comp_mem _ h := (Finset.notMem_empty _ h).elim
  mem_covered h := h.elim

/-- Concrete inhabited witness for `PeriodQuotientSystem`. -/
def pointPeriodSystem : PeriodQuotientSystem pointSubvarSpace where
  uniformBound := pointUniformSystem
  period_fiber_dichotomy _ _ _ _ _ _ := Or.inr le_rfl
  LocalGerm _ := Unit
  germOf _ _ := ()
  germLe _ _ := True
  germDim _ := 0
  germLe_trans _ _ := trivial
  germDim_mono _ := le_rfl
  germDim_of _ _ _ := rfl
  CutOutByEqs _ _ _ := True
  analytic_dim_thm _ := Nat.zero_le _
  preimageDomainGerm _ := ()
  special_preimage_germ_le _ := trivial
  domain_defining_system _ _ _ _ _ := ⟨(), (), rfl, trivial, trivial⟩
  singPreimage := emptyClosedSubset
  singPreimage_proper h := h.elim
  h _ := 0
  h_mono _ := le_rfl
  horizZeroGerm _ := ()
  horiz_cut_out _ := trivial
  HorizArc _ := Empty
  escapesDomain a := a.elim
  escaping_arc_of_not_le _ hnot := (hnot trivial).elim
  horizontal_ode_uniqueness _ a := a.elim
  negDegrees := {-1}
  negOne_mem := Finset.mem_singleton_self (-1)
  gradeDrop _ _ := 0
  gradeDrop_negOne _ _ := rfl
  gradeDrop_sum _ _ := by simp [pointSubvarSpace]
  RatSimpleFactor := Empty
  RealSimpleFactor q := q.elim
  realLevel q := q.elim
  realFactorContained _ q := q.elim
  ratFactorContained _ q := q.elim
  real_factor_contained_of_high_eq _ q := q.elim
  rat_factor_contained_of_real _ q := q.elim
  monodromy_orbit_forces_ambient _ _ _ := rfl

/-- Concrete inhabited witness for `GeometricVHSSystem`. -/
def pointGeometricVHS : GeometricVHSSystem pointSubvarSpace where
  uniformS := pointUniformSystem
  coverBase := pointSubvarSpace
  cover := pointPeriodSystem
  nu _ := ()
  preimageInput X := X
  preimageInput_ambient := rfl
  nu_ambient := rfl
  nu_relClosed h := h
  nu_mono _ _ _ := trivial
  nu_dim _ := rfl
  nu_d _ := rfl
  nu_r _ := rfl
  nu_mtGroup_iff _ _ _ := Iff.rfl
  lift_exists h := ⟨(), h, rfl⟩
  lift_enlargement _ hW _ _ _ := ⟨(), hW, rfl, trivial⟩

theorem interfaces_nonvacuous_proof :
    (∃ S : SubvarSpace, ∃ X : LocalClosedInput S, Nonempty (ArithmeticInput S X)) ∧
    (∃ S : SubvarSpace, ∃ t : ℕ, ∃ R : Fin (t + 2) → SubvarSpace,
      ∃ R_in : LocalClosedInput (R (Fin.last (t + 1))), Nonempty (IncidenceFamily S t R R_in)) ∧
    (∃ S : SubvarSpace, Nonempty (UniformGeometricSystem S)) ∧
    (∃ S : SubvarSpace, Nonempty (PeriodQuotientSystem S)) ∧
    (∃ S : SubvarSpace, Nonempty (GeometricVHSSystem S)) :=
  ⟨⟨pointSubvarSpace, pointSubvarSpace.ambientInput, ⟨pointArithmeticInput⟩⟩,
   ⟨pointSubvarSpace, 0, fun _ => pointSubvarSpace, pointSubvarSpace.ambientInput,
     ⟨pointIncidenceFamily⟩⟩,
   ⟨pointSubvarSpace, ⟨pointUniformSystem⟩⟩,
   ⟨pointSubvarSpace, ⟨pointPeriodSystem⟩⟩,
   ⟨pointSubvarSpace, ⟨pointGeometricVHS⟩⟩⟩

end GeometricHodgeZP
