/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# Restriction to an open subspace on derived categories

Let `U` be an open subspace of a ringed space `X`. Restriction of `O_X`-modules to `U` is exact, so
it induces a triangulated functor from the derived category of `X` to that of `U`.

## Main definitions

* `AlgebraicGeometry.RingedSpace.derivedRestrictModules`: the functor.
* `AlgebraicGeometry.RingedSpace.derivedRestrictModulesObjQIso`: its value on a complex is the
  restricted complex.
* `AlgebraicGeometry.RingedSpace.derivedRestrictHomologyIso` and
  `AlgebraicGeometry.RingedSpace.derivedRestrictSingleFunctorIso`: restriction commutes with
  cohomology and with placing a module in one degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace StrictlyPerfect

universe d d' u

namespace AlgebraicGeometry.RingedSpace

variable (X : RingedSpace.{u, u}) (U : Opens X.carrier)
  [HasDerivedCategory.{d} (OXMod.{u, u} X)]
  [HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]

/-- Restriction to an open subspace, on derived categories. -/
def derivedRestrictModules :
    DerivedCategory (OXMod.{u, u} X) ⥤
      DerivedCategory (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) :=
  (restrictModules.{u, u, u} X U).mapDerivedCategory

/-- Restriction to an open subspace commutes with the shift on derived categories. -/
instance instCommShiftDerivedRestrictModules : (derivedRestrictModules X U).CommShift ℤ :=
  inferInstanceAs ((restrictModules.{u, u, u} X U).mapDerivedCategory.CommShift ℤ)

/-- Restriction to an open subspace is a triangulated functor on derived categories. -/
instance isTriangulated_derivedRestrictModules : (derivedRestrictModules X U).IsTriangulated :=
  inferInstanceAs ((restrictModules.{u, u, u} X U).mapDerivedCategory.IsTriangulated)

/-- Restriction to an open subspace on derived categories is given by the restriction of
complexes. -/
def derivedRestrictModulesFactors :
    DerivedCategory.Q ⋙ derivedRestrictModules X U ≅
      (restrictModules X U).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  (restrictModules.{u, u, u} X U).mapDerivedCategoryFactors

/-- The derived restriction of a complex is the restricted complex. -/
def derivedRestrictModulesObjQIso (K : CochainComplex (OXMod.{u, u} X) ℤ) :
    (derivedRestrictModules X U).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (restrictComplex K U) :=
  (derivedRestrictModulesFactors X U).app K

/-- Restriction to an open subspace commutes with the cohomology of objects of the derived
category. -/
def derivedRestrictHomologyIso {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (U : Opens X.carrier) [HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]
    (i : ℤ) (E : DerivedCategory (OXMod.{u, u} X)) :
    (DerivedCategory.homologyFunctor (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) i).obj
        ((derivedRestrictModules X U).obj E) ≅
      (restrictModules X U).obj
        ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).obj E) :=
  ((restrictModules.{u, u, u} X U).mapDerivedCategoryHomologyIso i).app E

/-- The restriction to an open subspace of a module placed in one degree is the restricted module
placed in this degree. -/
def derivedRestrictSingleFunctorIso {X : RingedSpace.{u, u}}
    [HasDerivedCategory.{d} (OXMod.{u, u} X)] (U : Opens X.carrier)
    [HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]
    (j : ℤ) (M : OXMod.{u, u} X) :
    (derivedRestrictModules X U).obj ((DerivedCategory.singleFunctor (OXMod.{u, u} X) j).obj M) ≅
      (DerivedCategory.singleFunctor
          (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) j).obj ((restrictModules X U).obj M) :=
  ((restrictModules.{u, u, u} X U).mapDerivedCategorySingleFunctor j).app M

end AlgebraicGeometry.RingedSpace

end
