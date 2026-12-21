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

/-- Concrete inhabited witness for `HodgeStrictProjData 0 0 0 0`. -/
def zeroHodgeStrictProj : HodgeStrictProjData 0 0 0 0 where
  G_B := PUnit
  F0_B := ⊥
  g_A := ⊥
  G_ret := PUnit
  F0_ret := ⊥
  p := 0
  strict_B := by simp
  strict_A := by simp
  dB_eq := (Module.finrank_zero_of_subsingleton).symm
  dA_eq := (Module.finrank_zero_of_subsingleton).symm
  dπB_eq := (Module.finrank_zero_of_subsingleton).symm
  dπA_eq := (Module.finrank_zero_of_subsingleton).symm

/-- Concrete inhabited witness for `HodgeGraphSubquotientData 0 0 0 0`. -/
def zeroHodgeGraphSubquotient : HodgeGraphSubquotientData 0 0 0 0 where
  G_H := PUnit
  F0_H := ⊥
  g_H_Z := ⊥
  G_V := PUnit
  F0_V := ⊥
  ρ := 0
  strict_W := by simp
  strict_Z := by simp
  dHW_eq := (Module.finrank_zero_of_subsingleton).symm
  dHZ_eq := (Module.finrank_zero_of_subsingleton).symm
  dVW_eq := (Module.finrank_zero_of_subsingleton).symm
  dVZ_eq := (Module.finrank_zero_of_subsingleton).symm

/-- Concrete inhabited witness for `DescentInput`. -/
def pointDescentInput : DescentInput pointSubvarSpace pointSubvarSpace.ambientInput where
  DefinedOverQbar _ := True
  CdkIndex := Unit
  cdkFamily _ := {()}
  cdk_lift _ _ := ⟨(), (), Finset.mem_singleton_self (), trivial, trivial, le_rfl⟩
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

/-- Concrete inhabited witness for `ArithmeticInput`. -/
def pointArithmeticInput : ArithmeticInput pointSubvarSpace pointSubvarSpace.ambientInput where
  baseDescent := pointDescentInput
  S_level := pointSubvarSpace
  X_level := pointSubvarSpace.ambientInput
  levelDescent := pointDescentInput
  push _ := ()
  lift_exists _ _ := ⟨(), trivial, rfl, rfl, rfl⟩
  push_relClosed _ := trivial
  push_mono _ _ _ := trivial
  push_dim _ := rfl
  push_d _ := rfl
  cohomData :=
    { Summand := Empty
      degK := Empty.elim
      relDim := Empty.elim
      embedDim := Empty.elim
      relDim_le_embedDim := fun i => i.elim
      AffineFamily := Unit
      affineRelDim _ := 0
      InjPullbackFromSummand := Empty.elim
      InjPullbackAffine _ _ _ := True
      injPullback_comp {i} := i.elim
      affine_replacement := fun i => i.elim
      hamm_le_hyperplane_cut _ _ h := by omega
      IsPathGeomSummand := Empty.elim
      pathGeom_of_deg_gt_two_dim := fun i => i.elim
      pathGeom_of_inj_into_relDim_eq := fun i => i.elim
      IsPathGeomLevel := True
      pathGeomLevel_of_all_summands _ := trivial }
  S_int := pointSubvarSpace
  X_int := pointSubvarSpace.ambientInput
  EligibleInternal _ := True
  IsLow _ := True
  B_low _ := True
  H_low _ := True
  unbounded_optimizer_of_infinite hInf _ :=
    (hInf ((Set.finite_singleton ()).subset (fun x _ => by cases x; rfl))).elim
  openai_sampling_and_gap_lift _ _ _ _ :=
    ⟨{ Y_int := ()
       Y_int_rc := trivial
       Z_le_Y := trivial
       Y_int_low := trivial
       R := ℚ
       K := ℚ
       ι := RingHom.id ℚ
       ι_inj := Function.injective_id
       κ := ℚ
       π := RingHom.id ℚ
       mJ := Empty
       mΩ := Empty
       mP := Empty
       n := Empty
       J := Matrix.of Empty.elim
       Ω_mat := Matrix.of Empty.elim
       P0_mat := Matrix.of Empty.elim
       gap_JΩ := fun _ _ _ h => h
       gap_JΩP0 := fun _ _ _ h => h
       vbar := fun i => Fin.elim0 i
       vbar_ker_J := fun i => Fin.elim0 i
       vbar_ker_Ω := fun i => Fin.elim0 i
       vbar_P0_indep := by
         change LinearIndependent ℚ (fun i : Fin 0 => _)
         exact linearIndependent_empty_type
       V := PUnit
       W := PUnit
       dπ_q := 0
       diff := 0
       baseProj := 0
       baseProj_comp_dπ := fun _ => funext fun e => Empty.elim e
       ker_Ω_le := fun _ _ => rfl
       diff_rank_eq_dY := by simp [pointSubvarSpace]
       dπ_rank_le := by simp [pointSubvarSpace] }⟩
  low_implies_B_low _ _ _ := trivial
  low_implies_H_low _ _ _ _ := trivial

/-- Concrete inhabited witness for `IncidenceFamily`. -/
def pointIncidenceFamily :
    IncidenceFamily pointSubvarSpace 0 (fun _ => pointSubvarSpace) pointSubvarSpace.ambientInput where
  Yb := pointSubvarSpace.ambientInput
  dim_R0_le _ := le_rfl
  projIter _ _ := ()
  projIter_last _ := rfl
  Pt _ := Unit
  initPt := ()
  ptSubvar _ _ := ()
  slice _ _ _ := ()
  fiberComps _ _ _ := {()}
  segre_fiber_deg_bound _ _ _ := by
    change ({()} : Finset Unit).sum (fun _ => 1) ≤ 1
    simp
  prodSubvar _ _ := ()
  prod_relClosed_last _ _ := trivial
  prod_dim_zero _ _ := rfl
  prod_dim_succ _ _ _ := rfl
  proj_mono _ _ _ _ _ := trivial
  finite_list_joint_sample _ _ :=
    ⟨fun _ _ _ => (), fun _ _ _ _ _ => ⟨fun _ => ⟨trivial, trivial⟩, fun _ => rfl⟩⟩
  fiber_component_of_slice _ _ _ _ _ _ _ :=
    ⟨(), Finset.mem_singleton_self (), trivial, trivial, trivial, le_rfl⟩
  prefix_proj_hodge _ _ _ _ _ := ⟨zeroHodgeStrictProj⟩
  last_proj_hodge _ _ _ _ _ := ⟨zeroHodgeStrictProj⟩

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
  subquotient_hodge_graph _ := ⟨zeroHodgeGraphSubquotient⟩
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
  mtLe _ _ := True
  mtLe_antisymm _ _ := rfl
  mtLe_mono _ := trivial
  Pt := Unit
  memPt _ _ := True
  memPt_mono _ _ := trivial
  dPt _ := 0
  d_ge_dPt _ _ _ := le_rfl
  ImgSubvar := Unit
  imgLe _ _ := True
  imgDim _ := 0
  imgDim_mono _ := le_rfl
  pClosure _ := ()
  pClosure_mono _ := trivial
  r_eq_imgDim _ := rfl
  ImgPt := Unit
  pPt _ := ()
  dPt_eq_of_pPt_eq _ := rfl
  pullbackComps _ Z _ := {Z}
  pullbackComps_spec _ Z _ hZ _ _ W hW := by
    rw [Finset.mem_singleton.mp hW]
    exact ⟨hZ, trivial, trivial⟩
  pullbackComps_covers_Z _ Z _ _ _ _ := ⟨Z, Finset.mem_singleton_self Z, trivial⟩
  chevalley_hodge_generic_over_Z _ _ _ _ _ _ _ _ _ _ := ⟨(), (), trivial, trivial, rfl, rfl⟩
  FiberGerm := Unit
  fiberGermOf _ _ := ()
  fiberGermDim _ := 0
  general_pt_fiber_germ_eq _ _ _ _ _ _ _ _ := ⟨(), trivial, rfl, rfl⟩
  fiber_dim_thm _ _ _ := le_rfl
  LocalGerm _ := Unit
  germOf _ _ := ()
  germLe _ _ := True
  germDim _ := 0
  IsIrredGerm _ := True
  germInter _ _ := ()
  germLe_refl _ := trivial
  germLe_trans _ _ := trivial
  germDim_mono _ := le_rfl
  germDim_of _ _ _ := rfl
  germInter_le_left _ _ := trivial
  germInter_le_right _ _ := trivial
  germInter_eq_left_of_le _ := rfl
  exists_irred_comp_not_le hnot := (hnot trivial).elim
  proper_subgerm_dim_lt _ hnot := (hnot trivial).elim
  general_hyperplane_cut h2 _ := by omega
  CutOutByEqs _ _ _ := True
  analytic_dim_thm _ := Nat.zero_le _
  preimageDomainGerm _ := ()
  irred_zero_dim_le_preimage _ _ := trivial
  cdk_preimage_comp_le_subvar _ _ _ _ := ⟨(), trivial, trivial, trivial, trivial⟩
  domain_defining_system _ _ _ _ _ := ⟨(), (), rfl, trivial, trivial⟩
  singPreimage := emptyClosedSubset
  singPreimage_proper h := h.elim
  h _ := 0
  h_mono _ := le_rfl
  horizZeroGerm _ := ()
  horiz_cut_out _ := trivial
  CurveArc _ := Empty
  curveEscapesPreimage a := a.elim
  normalize_curve_germ _ _ _ hnot := (hnot trivial).elim
  curveChart _ a := a.elim
  curveEscapes_imp_chart_ne_zero _ a := a.elim
  negDegrees := {-1}
  negOne_mem := Finset.mem_singleton_self (-1)
  gradeDrop _ _ := 0
  gradeDrop_negOne _ _ := rfl
  gradeDrop_sum _ _ := by simp [pointSubvarSpace]
  RatSimpleFactor := Empty
  RatLie q := q.elim
  ratLieRing q := q.elim
  ratLieAlg q := q.elim
  ratLieFin q := q.elim
  ratLieSimple q := q.elim
  gZInterRat _ q := q.elim
  RealSimpleFactor q := q.elim
  RealLie q := q.elim
  realLieRing q := q.elim
  realLieAlg q := q.elim
  realLieFin q := q.elim
  realLieSimple q := q.elim
  realIdeal q := q.elim
  realIdeal_ne_bot q := q.elim
  realEmbed q := q.elim
  realIdeal_le_range q := q.elim
  realLevel q := q.elim
  realHodgeData q := q.elim
  realHodge_pol_definite q := q.elim
  gZInterRealC _ q := q.elim
  gZInterRealC_conj _ q := q.elim
  gZInterRealC_real_mem _ q := q.elim
  realHodge_negDeg_mem q := q.elim
  gZInterRealC_piece_of_drop_zero _ q := q.elim
  monodromy_orbit_in_preimage _ _ _ := trivial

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
