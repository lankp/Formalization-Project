/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/HigherDerivedFunctors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Preliminaries.Tags.StacksAttribute

/-!
# The right derived functor of an exact functor

Let `F : A ⥤ B` be an exact functor of abelian categories.  The functor `F.mapDerivedCategory` that
it induces on the derived categories is its right derived functor.

## Main results

* `CategoryTheory.Functor.hasPointwiseRightDerivedFunctor_and_isRightDerivedFunctor`: the right
  derived functor of an exact functor is the functor itself on complexes ([Stacks, Tag 015F], (3)).
* `CategoryTheory.Functor.isIso_unit_app_iff_of_isRightDerivedFunctor`: the units of two right
  derived functors of one functor are invertible at the same objects.

## References

* [Stacks Project, Tag 015F](https://stacks.math.columbia.edu/tag/015F)
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

section Unit

variable {C D H : Type*} [Category* C] [Category* D] [Category* H] {L : C ⥤ D} {F : C ⥤ H}
  (RF : D ⥤ H) (α : F ⟶ L ⋙ RF) (RF' : D ⥤ H) (α' : F ⟶ L ⋙ RF') (W : MorphismProperty C)
  [L.IsLocalization W] [RF.IsRightDerivedFunctor α W] [RF'.IsRightDerivedFunctor α' W]

include W in
/-- The units of two right derived functors of one functor are invertible at the same objects. -/
lemma isIso_unit_app_iff_of_isRightDerivedFunctor (X : C) :
    IsIso (α.app X) ↔ IsIso (α'.app X) := by
  have : IsIso (RF.rightDerivedDesc α W RF' α') :=
    (RF.isRightDerivedFunctor_iff_isIso_rightDerivedDesc α W RF' α').1 inferInstance
  rw [← RF.rightDerived_fac_app α W RF' α' X]
  exact (isIso_comp_right_iff _ _).symm

end Unit

open Limits

variable {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  [Category* B] [Abelian B] [HasDerivedCategory B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor carries quasi-isomorphisms to isomorphisms of the derived category. -/
lemma isInvertedBy_mapHomotopyCategory_comp_Qh :
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).IsInvertedBy
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) :=
  (MorphismProperty.IsInvertedBy.iff_of_iso _ F.mapDerivedCategoryFactorsh).1
    (MorphismProperty.IsInvertedBy.of_comp _ _ (Localization.inverts DerivedCategory.Qh _) _)

/-- **Stacks 015F (3).**  The right derived functor `D(A) ⥤ D(B)` of an exact functor `F` is
everywhere defined, and it is `F.mapDerivedCategory`. -/
@[stacks 015F "(3)"]
theorem hasPointwiseRightDerivedFunctor_and_isRightDerivedFunctor :
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasPointwiseRightDerivedFunctor
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ∧
      F.mapDerivedCategory.IsRightDerivedFunctor F.mapDerivedCategoryFactorsh.inv
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) :=
  ⟨hasPointwiseRightDerivedFunctor_of_inverts _ F.isInvertedBy_mapHomotopyCategory_comp_Qh,
    isRightDerivedFunctor_of_inverts _ _ F.mapDerivedCategoryFactorsh⟩

/-- A right derived functor of an exact functor `F` is `F.mapDerivedCategory`. -/
def rightDerivedIsoMapDerivedCategory (RF : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] :
    RF ≅ F.mapDerivedCategory :=
  have := isRightDerivedFunctor_of_inverts (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    F.mapDerivedCategory F.mapDerivedCategoryFactorsh
  rightDerivedUnique RF F.mapDerivedCategory α F.mapDerivedCategoryFactorsh.inv
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))

end CategoryTheory.Functor
