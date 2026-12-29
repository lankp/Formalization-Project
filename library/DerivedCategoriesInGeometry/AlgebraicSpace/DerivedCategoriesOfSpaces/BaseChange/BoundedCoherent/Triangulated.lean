/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Triangulated.Defs
public import Preliminaries.CohomologyOnSites.Perfect.PseudoCoherenceAndTorAmplitudeGeneral
public import Preliminaries.CohomologyOnSites.PseudoCoherent.TriangulatedSubcategory
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleStructureSheafPerfect
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.Basic

/-!
# `D^b_qc` and `D^b_coh` are triangulated

Closure of `D^b_qc(X)` and `D^b_coh(X)` under cones and shifts, used throughout GL26 (cones of
units and counits in §§10–12, the cone `C_f` of §11).

## Main results

* `isGE_obj₃`, `isLE_obj₃`, `dbqc_obj₃`: in a distinguished triangle of `D(𝒪_X)` whose first two
  vertices lie in `D^b_qc(X)`, so does the third (Stacks 06UQ and the standard `t`-structure).
* `dbCoh_obj₃`, `dbCoh_shift`: `D^b_coh(X)` is closed under cones and shifts.
* `isClosedUnderIsomorphisms_dbCoh`: `D^b_coh(X)` is closed under isomorphisms.

The instance `isTriangulated_dbCoh`, that `D^b_coh(X)` is a triangulated subcategory of `D(𝒪_X)`, is
in
`AlgebraicSpace/DerivedCategoriesOfSpaces/DerivedCategory/Triangulated/Defs.lean`.
Pseudo-coherence:
AxiomMath's `RingedSite.isPseudoCoherent_of_distinguished_general` (Stacks 08FV)
and `RingedSite.isPseudoCoherentObject_shift`.

## Implementation notes

The proofs use Stacks 06UQ (AxiomMath's
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`).

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 06UQ, 08FV.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace


universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### `D^b_qc` -/

/-- `1 + (b - 1) = b` (stated apart: arithmetic tactics are slow in the context below). -/
theorem one_add_sub_one (b : ℤ) : 1 + (b - 1) = b := by
  lia

/-- In a distinguished triangle `T`, `T.obj₃ ∈ D^{≥ m}` if `T.obj₂` and `T.obj₁[1]` are. -/
theorem isGE_obj₃ {Z : AlgebraicSpaces B S hS} {T : Triangle (D B S hS Z)}
    (hT : T ∈ distTriang (D B S hS Z)) (m : ℤ)
    (e₂ : DerivedCategory.TStructure.t.IsGE T.obj₂ m)
    (e₁ : DerivedCategory.TStructure.t.IsGE (T.obj₁⟦(1 : ℤ)⟧) m) : T.obj₃.IsGE m :=
  DerivedCategory.TStructure.t.isGE₂ T.rotate (rot_of_distTriang _ hT) m e₂ e₁

/-- In a distinguished triangle `T`, `T.obj₃ ∈ D^{≤ m}` if `T.obj₂` and `T.obj₁[1]` are. -/
theorem isLE_obj₃ {Z : AlgebraicSpaces B S hS} {T : Triangle (D B S hS Z)}
    (hT : T ∈ distTriang (D B S hS Z)) (m : ℤ)
    (e₂ : DerivedCategory.TStructure.t.IsLE T.obj₂ m)
    (e₁ : DerivedCategory.TStructure.t.IsLE (T.obj₁⟦(1 : ℤ)⟧) m) : T.obj₃.IsLE m :=
  DerivedCategory.TStructure.t.isLE₂ T.rotate (rot_of_distTriang _ hT) m e₂ e₁

/-- **Two out of three for `D^b_qc`**: in a distinguished triangle of `D(𝒪_Z)`, if the first two
terms lie in `D^b_qc` then so does the third.  From Stacks 06UQ (`D_qc` is triangulated) and the
`t`-structure. -/
theorem dbqc_obj₃ {Z : AlgebraicSpaces B S hS}
    {T : Triangle (D B S hS Z)} (hT : T ∈ distTriang (D B S hS Z)) (h₁ : Dbqc Z T.obj₁)
    (h₂ : Dbqc Z T.obj₂) : Dbqc Z T.obj₃ := by
  have : (Dqc Z).IsClosedUnderIsomorphisms := AlgebraicSpace.isClosedUnderIsomorphisms_dqc Z
  obtain ⟨⟨a₁, b₁, ha₁, hb₁⟩, hq₁⟩ := (Perfectness.dbqc_iff _).1 h₁
  obtain ⟨⟨a₂, b₂, ha₂, hb₂⟩, hq₂⟩ := (Perfectness.dbqc_iff _).1 h₂
  refine (Perfectness.dbqc_iff _).2 ⟨⟨min (a₁ - 1) a₂, max (b₁ - 1) b₂,
    isGE_obj₃ hT _ ?_ ?_, isLE_obj₃ hT _ ?_ ?_⟩, (Dqc Z).ext_of_isTriangulatedClosed₃ _ hT hq₁ hq₂⟩
  · exact DerivedCategory.TStructure.t.isGE_of_ge _ _ a₂ (min_le_right _ _)
  · have : DerivedCategory.TStructure.t.IsGE (T.obj₁⟦(1 : ℤ)⟧) (a₁ - 1) :=
      DerivedCategory.TStructure.t.isGE_shift T.obj₁ a₁ 1 (a₁ - 1) (one_add_sub_one a₁)
    exact DerivedCategory.TStructure.t.isGE_of_ge _ _ (a₁ - 1) (min_le_left _ _)
  · exact DerivedCategory.TStructure.t.isLE_of_le _ b₂ _ (le_max_right _ _)
  · have : DerivedCategory.TStructure.t.IsLE (T.obj₁⟦(1 : ℤ)⟧) (b₁ - 1) :=
      DerivedCategory.TStructure.t.isLE_shift T.obj₁ b₁ 1 (b₁ - 1) (one_add_sub_one b₁)
    exact DerivedCategory.TStructure.t.isLE_of_le _ (b₁ - 1) _ (le_max_left _ _)

/-! ### `D^b_coh` -/

/-- **`D^b_coh` is closed under cones**: in a distinguished triangle of `D(𝒪_Z)` whose first two
terms lie in `D^b_coh`, so does the third. -/
theorem dbCoh_obj₃ {Z : AlgebraicSpaces B S hS} {T : Triangle (D B S hS Z)}
    (hT : T ∈ distTriang (D B S hS Z)) (h₁ : DbCoh Z T.obj₁) (h₂ : DbCoh Z T.obj₂) :
    DbCoh Z T.obj₃ :=
  ⟨dbqc_obj₃ hT h₁.1 h₂.1,
    (RingedSite.isPseudoCoherent_of_distinguished_general
      (smallEtaleRingedSite B S hS Z.1 Z.2) T hT).1 h₁.2 h₂.2⟩

/-- **`D^b_qc` is closed under shifts.** -/
theorem dbqc_shift {Z : AlgebraicSpaces B S hS} {E : D B S hS Z} (hE : Dbqc Z E) (n : ℤ) :
    Dbqc Z (E⟦n⟧) := by
  obtain ⟨⟨a, b, ha, hb⟩, hq⟩ := (Perfectness.dbqc_iff _).1 hE
  refine (Perfectness.dbqc_iff _).2 ⟨⟨a - n, b - n, ?_, ?_⟩, (Dqc Z).le_shift n _ hq⟩
  · exact DerivedCategory.TStructure.t.isGE_shift E a n (a - n) (add_sub_cancel n a)
  · exact DerivedCategory.TStructure.t.isLE_shift E b n (b - n) (add_sub_cancel n b)

/-- **`D^b_coh` is closed under shifts.** -/
theorem dbCoh_shift {Z : AlgebraicSpaces B S hS} {E : D B S hS Z} (hE : DbCoh Z E) (n : ℤ) :
    DbCoh Z (E⟦n⟧) :=
  ⟨dbqc_shift hE.1 n, RingedSite.isPseudoCoherentObject_shift _ hE.2 n⟩

/-- `D^b_coh(X)` is closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_dbCoh (Z : AlgebraicSpaces B S hS) :
    (DbCoh Z).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ ⟨Perfectness.dbqc_of_iso e h.1, isPseudoCoherent_of_iso e h.2⟩⟩

end DCAG.BaseChange

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- `D^b_coh(X) ⊆ D_qc(X)`. -/
theorem dbCoh_le_dqc : DbCoh X ≤ Dqc X := fun _ h ↦ h.1.2

end DCAG.BaseChange
