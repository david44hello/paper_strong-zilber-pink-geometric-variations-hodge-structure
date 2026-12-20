-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace GeometricHodgeZP

open scoped BigOperators

/-- Abstract model of nonempty irreducible locally closed subvarieties of a smooth
irreducible quasi-projective complex base `S`, equipped with a fixed locally closed
projective embedding and a polarizable pure integral variation of Hodge structure `V`.

Dimensions, generic Mumford--Tate groups, flag-orbit dimensions `d`, and generic period
ranks `r` are intrinsic to `S` and `V`. General (possibly empty or reducible) locally
closed subsets are modeled separately via `LocalClosedInput S`. -/
structure SubvarSpace where
  /-- Nonempty irreducible locally closed subvarieties of `S`. -/
  Subvar : Type
  /-- The ambient base variety `S`. -/
  ambient : Subvar
  /-- Set-theoretic inclusion `Z ⊆ W`. -/
  le : Subvar → Subvar → Prop
  /-- `relClosedIn Z X` means `Z` is relatively closed in the irreducible `X`. -/
  relClosedIn : Subvar → Subvar → Prop
  /-- Algebraic dimension `dim Z`. -/
  dim : Subvar → ℕ
  /-- Dimension `d(Z)` of the complex Hodge-flag orbit under the generic Mumford--Tate group. -/
  d : Subvar → ℕ
  /-- Generic rank `r(Z)` of a locally marked period map on the smooth locus of `Z`. -/
  r : Subvar → ℕ
  /-- Projective-closure degree `deg Z` in the fixed locally closed embedding of `S`. -/
  deg : Subvar → ℕ
  /-- Type of generic Mumford--Tate groups (compared along nested inclusions in compatible
  local markings). -/
  MTGroup : Type
  /-- Generic Mumford--Tate group `M_Z`. -/
  mtGroup : Subvar → MTGroup
  le_refl : ∀ Z, le Z Z
  le_trans : ∀ {A B C}, le A B → le B C → le A C
  le_antisymm : ∀ {A B}, le A B → le B A → A = B
  le_ambient : ∀ Z, le Z ambient
  relClosedIn_le : ∀ {Z X}, relClosedIn Z X → le Z X
  relClosedIn_refl : ∀ X, relClosedIn X X
  relClosedIn_trans : ∀ {Z W X}, relClosedIn Z W → relClosedIn W X → relClosedIn Z X
  relClosedIn_of_le : ∀ {Z W X}, relClosedIn Z X → le Z W → le W X → relClosedIn Z W
  dim_mono : ∀ {Z W}, le Z W → dim Z ≤ dim W
  dim_lt_of_relClosed_ne : ∀ {Z W}, relClosedIn Z W → Z ≠ W → dim Z < dim W
  d_mono : ∀ {Z W}, le Z W → d Z ≤ d W
  r_mono : ∀ {Z W}, le Z W → r Z ≤ r W
  r_le_dim : ∀ Z, r Z ≤ dim Z
  deg_pos : ∀ Z, 0 < deg Z
  mtGroup_eq_imp_d_eq : ∀ {Z W}, mtGroup Z = mtGroup W → d Z = d W

/-- A general (possibly empty or reducible) locally closed subset `X ⊆ S`, represented by
the set of nonempty irreducible subvarieties `Z ⊆ S` that are relatively closed in `X`. -/
structure LocalClosedInput (S : SubvarSpace) where
  /-- Nonempty irreducible subvarieties of `S` that are relatively closed in `X`. -/
  relClosed : Set S.Subvar
  /-- If `Z, W` are relatively closed in `X` and `Z ⊆ W`, then `Z` is relatively closed in `W`. -/
  relClosed_of_le : ∀ {Z W}, Z ∈ relClosed → W ∈ relClosed → S.le Z W → S.relClosedIn Z W
  /-- Downward closure under relative closedness: if `W` is relatively closed in `X` and
  `Z` is relatively closed in `W`, then `Z` is relatively closed in `X`. -/
  relClosed_downward : ∀ {Z W}, W ∈ relClosed → S.relClosedIn Z W → Z ∈ relClosed

namespace SubvarSpace

/-- View an irreducible locally closed subvariety `X : S.Subvar` as a `LocalClosedInput S`. -/
def asInput (S : SubvarSpace) (X : S.Subvar) : LocalClosedInput S where
  relClosed := { Z | S.relClosedIn Z X }
  relClosed_of_le hZ hW hZW := S.relClosedIn_of_le hZ hZW (S.relClosedIn_le hW)
  relClosed_downward hW hZW := S.relClosedIn_trans hZW hW

/-- The entire ambient base `S` as a `LocalClosedInput S`. -/
def ambientInput (S : SubvarSpace) : LocalClosedInput S :=
  S.asInput S.ambient

/-- Closed irreducible subvariety of the ambient base `S`. -/
def isClosed (S : SubvarSpace) (Z : S.Subvar) : Prop :=
  S.relClosedIn Z S.ambient

/-- Base-dimension defect `e(Z) = d(Z) - dim Z`. -/
def eDefect (S : SubvarSpace) (Z : S.Subvar) : ℤ :=
  (S.d Z : ℤ) - (S.dim Z : ℤ)

/-- Hodge (period-dimension) defect `δ(Z) = d(Z) - r(Z)`. -/
def deltaDefect (S : SubvarSpace) (Z : S.Subvar) : ℤ :=
  (S.d Z : ℤ) - (S.r Z : ℤ)

/-- Generic fiber dimension `f(Z) = dim Z - r(Z)` of the period map on `Z`. -/
def fiberDim (S : SubvarSpace) (Z : S.Subvar) : ℕ :=
  S.dim Z - S.r Z

/-- `Z` is an `e`-optimal subvariety of a general locally closed input `X : LocalClosedInput S`. -/
def IsEOptimalIn (S : SubvarSpace) (X : LocalClosedInput S) (Z : S.Subvar) : Prop :=
  Z ∈ X.relClosed ∧
    ∀ W, W ∈ X.relClosed → S.le Z W → Z ≠ W → S.eDefect Z < S.eDefect W

/-- `Z` is a `δ`-optimal subvariety of a general locally closed input `X : LocalClosedInput S`. -/
def IsDeltaOptimalIn (S : SubvarSpace) (X : LocalClosedInput S) (Z : S.Subvar) : Prop :=
  Z ∈ X.relClosed ∧
    ∀ W, W ∈ X.relClosed → S.le Z W → Z ≠ W → S.deltaDefect Z < S.deltaDefect W

/-- `Z` is an `e`-optimal subvariety of an irreducible locally closed input `X : S.Subvar`. -/
def IsEOptimal (S : SubvarSpace) (X Z : S.Subvar) : Prop :=
  S.IsEOptimalIn (S.asInput X) Z

/-- `Z` is a `δ`-optimal subvariety of an irreducible locally closed input `X : S.Subvar`. -/
def IsDeltaOptimal (S : SubvarSpace) (X Z : S.Subvar) : Prop :=
  S.IsDeltaOptimalIn (S.asInput X) Z

/-- Set `O_e(X)` of `e`-optimal subvarieties of a general locally closed input `X`. -/
def eOptimaIn (S : SubvarSpace) (X : LocalClosedInput S) : Set S.Subvar :=
  { Z | S.IsEOptimalIn X Z }

/-- Set `O_δ(X)` of `δ`-optimal subvarieties of a general locally closed input `X`. -/
def deltaOptimaIn (S : SubvarSpace) (X : LocalClosedInput S) : Set S.Subvar :=
  { Z | S.IsDeltaOptimalIn X Z }

/-- Set `O_e(X)` for an irreducible locally closed input `X : S.Subvar`. -/
def eOptima (S : SubvarSpace) (X : S.Subvar) : Set S.Subvar :=
  S.eOptimaIn (S.asInput X)

/-- Set `O_δ(X)` for an irreducible locally closed input `X : S.Subvar`. -/
def deltaOptima (S : SubvarSpace) (X : S.Subvar) : Set S.Subvar :=
  S.deltaOptimaIn (S.asInput X)

/-- Total degree `Σ(X) = ∑_{Z ∈ O_e(X)} deg Z` on a general locally closed input `X`,
interpreted as the supremum over finite subsums in `ENat`. -/
noncomputable def sigmaEIn (S : SubvarSpace) (X : LocalClosedInput S) : ENat :=
  ⨆ (F : Finset S.Subvar) (_ : ∀ Z ∈ F, S.IsEOptimalIn X Z), ((F.sum S.deg : ℕ) : ENat)

/-- Total degree `Σ(X)` on an irreducible locally closed input `X : S.Subvar`. -/
noncomputable def sigmaE (S : SubvarSpace) (X : S.Subvar) : ENat :=
  S.sigmaEIn (S.asInput X)

/-- A closed irreducible subvariety `Z ⊆ S` is special if it is maximal among closed
irreducible subvarieties for its generic Mumford--Tate group. -/
def IsSpecial (S : SubvarSpace) (Z : S.Subvar) : Prop :=
  S.isClosed Z ∧ ∀ W, S.isClosed W → S.le Z W → S.mtGroup W = S.mtGroup Z → W = Z

/-- A proper (strict) special subvariety of `S`. -/
def IsProperSpecial (S : SubvarSpace) (Z : S.Subvar) : Prop :=
  S.IsSpecial Z ∧ Z ≠ S.ambient

/-- Numerical atypicality condition `δ(Z) < δ(S)` of Baldi--Klingler--Ullmo Definition 2.2. -/
def IsNumAtypical (S : SubvarSpace) (Z : S.Subvar) : Prop :=
  S.IsProperSpecial Z ∧ S.deltaDefect Z < S.deltaDefect S.ambient

/-- Singular-image atypicality condition of Baldi--Klingler--Ullmo Definition 2.2:
a proper special subvariety whose period image lies in the singular locus of the closed
period image (i.e., `Z ⊆ p⁻¹(M_sing)`). -/
def IsSingAtypical (S : SubvarSpace) (singLocus : Set S.Subvar) (Z : S.Subvar) : Prop :=
  S.IsProperSpecial Z ∧ Z ∈ singLocus

/-- Combined atypical special subvariety (either numerical or singular-image clause). -/
def IsAtypical (S : SubvarSpace) (singLocus : Set S.Subvar) (Z : S.Subvar) : Prop :=
  S.IsNumAtypical Z ∨ S.IsSingAtypical singLocus Z

/-- A locus `P` of subvarieties is a finite union of members of `P` if there is a finite
subset `F ⊆ P` such that every `Z ∈ P` is contained in some `W ∈ F`. -/
def IsFiniteUnionOf (S : SubvarSpace) (P : Set S.Subvar) : Prop :=
  ∃ F : Finset S.Subvar, (∀ W ∈ F, W ∈ P) ∧ ∀ Z ∈ P, ∃ W ∈ F, S.le Z W

/-- A special subvariety `Z` is maximal among special subvarieties contained in a subset `B`. -/
def IsMaximalSpecialIn (S : SubvarSpace) (B : Set S.Subvar) (Z : S.Subvar) : Prop :=
  S.IsSpecial Z ∧ Z ∈ B ∧ ∀ W, S.IsSpecial W → W ∈ B → S.le Z W → W = Z

end SubvarSpace

/-- Open restriction of a general locally closed input `U` inside a general locally closed
input `X` (Section 3.1): taking relative closure in `X` and intersecting with `U` preserves
`dim`, `d`, `deg`, and strict inclusions between relatively closed irreducibles meeting `U`. -/
structure OpenRestrictionData (S : SubvarSpace) (U X : LocalClosedInput S) where
  /-- Relative closure in `X` of a relatively closed irreducible subset of `U`. -/
  closureInX : S.Subvar → S.Subvar
  /-- Restriction to `U` of a relatively closed irreducible subset of `X` meeting `U`. -/
  restrictToU : S.Subvar → S.Subvar
  closure_relClosed : ∀ {Z}, Z ∈ U.relClosed → closureInX Z ∈ X.relClosed
  closure_le : ∀ {Z}, Z ∈ U.relClosed → S.le Z (closureInX Z)
  closure_mono : ∀ {Z W}, Z ∈ U.relClosed → W ∈ U.relClosed → S.le Z W →
    S.le (closureInX Z) (closureInX W)
  closure_injective : ∀ {Z W}, Z ∈ U.relClosed → W ∈ U.relClosed →
    closureInX Z = closureInX W → Z = W
  closure_dim : ∀ {Z}, Z ∈ U.relClosed → S.dim (closureInX Z) = S.dim Z
  closure_d : ∀ {Z}, Z ∈ U.relClosed → S.d (closureInX Z) = S.d Z
  closure_deg : ∀ {Z}, Z ∈ U.relClosed → S.deg (closureInX Z) = S.deg Z
  restrict_relClosed : ∀ {Z W}, Z ∈ U.relClosed → W ∈ X.relClosed →
    S.le (closureInX Z) W → restrictToU W ∈ U.relClosed
  restrict_le : ∀ {Z W}, Z ∈ U.relClosed → W ∈ X.relClosed →
    S.le (closureInX Z) W → S.le Z (restrictToU W)
  restrict_dim : ∀ {Z W}, Z ∈ U.relClosed → W ∈ X.relClosed →
    S.le (closureInX Z) W → S.dim (restrictToU W) = S.dim W
  restrict_d : ∀ {Z W}, Z ∈ U.relClosed → W ∈ X.relClosed →
    S.le (closureInX Z) W → S.d (restrictToU W) = S.d W
  restrict_ne : ∀ {Z W}, Z ∈ U.relClosed → W ∈ X.relClosed →
    S.le (closureInX Z) W → closureInX Z ≠ W → Z ≠ restrictToU W

end GeometricHodgeZP
