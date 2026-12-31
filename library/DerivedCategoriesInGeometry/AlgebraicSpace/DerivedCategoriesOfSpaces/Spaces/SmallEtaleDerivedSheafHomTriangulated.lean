/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedSheafHomTriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackTriangulated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedSheafHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# The derived internal Hom is triangulated in the first variable

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedSheafHomFlipObjIso`: the functor `RHom(-, M)` on an
  algebraic space is that on the small model of its étale site.

## Main results

* `AlgebraicGeometry.Space.commShiftSmallEtaleDerivedSheafHomFlipObj`,
  `AlgebraicGeometry.Space.isTriangulated_smallEtaleDerivedSheafHom_flip_obj`: the functor
  `RHom(-, M) : D(𝒪_X)ᵒᵖ ⥤ D(𝒪_X)` is triangulated.

## References

* [Stacks Project, Tag 08JC](https://stacks.math.columbia.edu/tag/08JC)
* [Stacks Project, Tag 08DH](https://stacks.math.columbia.edu/tag/08DH)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite CategoryTheory.Pretriangulated.Opposite

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] abelianSmallEtaleModules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- The functor `RHom(-, M)` on an algebraic space is that on the small model, composed with the
equivalences of derived categories. -/
def smallEtaleDerivedSheafHomFlipObjIso
    (M : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    (smallEtaleDerivedSheafHom B S hS X).flip.obj M ≅
      (smallEtaleModelModulesEquivalence B S hS X).functor.mapDerivedCategory.op ⋙
        (RingedSite.derivedSheafHomBifunctor (smallEtaleModelRingedSite B S hS X.1 X.2)).flip.obj
          ((smallEtaleModelModulesEquivalence B S hS X).functor.mapDerivedCategory.obj M) ⋙
        (smallEtaleModelModulesEquivalence B S hS X).inverse.mapDerivedCategory :=
  Iso.refl _

/-- The functor `RHom(-, M)` on an algebraic space commutes with shifts. -/
noncomputable instance commShiftSmallEtaleDerivedSheafHomFlipObj
    (M : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    ((smallEtaleDerivedSheafHom B S hS X).flip.obj M).CommShift ℤ :=
  Functor.CommShift.ofIso (smallEtaleDerivedSheafHomFlipObjIso B S hS X M).symm ℤ

/-- The functor `RHom(-, M)` on an algebraic space is triangulated. -/
instance isTriangulated_smallEtaleDerivedSheafHom_flip_obj
    (M : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    ((smallEtaleDerivedSheafHom B S hS X).flip.obj M).IsTriangulated := by
  have :=
    Functor.CommShift.ofIso_compatibility (smallEtaleDerivedSheafHomFlipObjIso B S hS X M).symm ℤ
  exact Functor.isTriangulated_of_iso (smallEtaleDerivedSheafHomFlipObjIso B S hS X M).symm

end AlgebraicGeometry.Space

end
