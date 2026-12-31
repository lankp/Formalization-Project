/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ScalarRestrictionStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.DerivedScalarRestriction
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.StalkRestrictOpen
public import Preliminaries.SheavesOfModules.StalkRestrictOpenExactness
public import Preliminaries.SheavesOfModules.StalkRestrictScalars

/-!
# The stalk of restriction of scalars along `f⁻¹𝒪_S ⟶ 𝒪_X`

Let `f : X ⟶ S` be a morphism of schemes and `y` a point of `X`. The stalk at `y` of an
`𝒪_X`-module, read as a module over `f⁻¹𝒪_S`, is the stalk of the `𝒪_X`-module with scalars
restricted along the stalk of `f⁻¹𝒪_S ⟶ 𝒪_X`. The same holds for the derived categories.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.stalkFunctorScalarRestrictionIso`: the comparison on modules.
* `AlgebraicGeometry.Scheme.Hom.derivedStalkFunctorScalarRestrictionIso`: the same comparison on
  derived categories, for arbitrary models of the three derived categories involved.
* `AlgebraicGeometry.Scheme.Hom.derivedScalarRestrictionCompDerivedStalkIso`: the splitting that
  turns the previous one into a statement about
  `AlgebraicGeometry.Scheme.Hom.derivedScalarRestriction`.

## References

* [Stacks, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
* [Stacks, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe d d' e u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (y : X)

/-- The stalk at `y` of an `𝒪_X`-module, considered over `f⁻¹𝒪_S`, is the stalk of the module with
scalars restricted along the stalk of `f⁻¹𝒪_S ⟶ 𝒪_X`. -/
public def stalkFunctorScalarRestrictionIso :
    scalarRestriction f ⋙
        SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u} (RingedSpace.inverseImage S.toRingedSpace f.base)) y ≅
      SheafOfModules.stalkFunctor (structureSheafOfRings.{u} X.toRingedSpace) y ⋙
        ModuleCat.restrictScalars.{u}
          (SemilinearStalk.ringStalkMap (inverseImageRingToStructure f).hom y).hom :=
  SheafOfModules.stalkFunctorRestrictScalarsFunctorIso (inverseImageRingToStructure f) y

/-! ### Exactness of the stalk functors -/

/-- The stalk functor of the inverse-image ringed space is additive. -/
public instance additive_stalkFunctor_inverseImage :
    (SheafOfModules.stalkFunctor
      (structureSheafOfRings.{u}
        (RingedSpace.inverseImage S.toRingedSpace f.base)) y).Additive :=
  RingedSpace.additive_stalkFunctor (RingedSpace.inverseImage S.toRingedSpace f.base) y

/-- The stalk functor of the inverse-image ringed space is left exact. -/
public instance preservesFiniteLimits_stalkFunctor_inverseImage :
    PreservesFiniteLimits (SheafOfModules.stalkFunctor
      (structureSheafOfRings.{u} (RingedSpace.inverseImage S.toRingedSpace f.base)) y) :=
  RingedSpace.preservesFiniteLimits_stalkFunctor
    (RingedSpace.inverseImage S.toRingedSpace f.base) y

/-- The stalk functor of the inverse-image ringed space is right exact. -/
public instance preservesFiniteColimits_stalkFunctor_inverseImage :
    PreservesFiniteColimits (SheafOfModules.stalkFunctor
      (structureSheafOfRings.{u} (RingedSpace.inverseImage S.toRingedSpace f.base)) y) :=
  RingedSpace.preservesFiniteColimits_stalkFunctor
    (RingedSpace.inverseImage S.toRingedSpace f.base) y

/-- `AlgebraicGeometry.RingedSpace.additive_stalkFunctor` at the ringed space of `X`, with the
point written as a point of `X`. -/
public instance additive_stalkFunctor_scheme :
    (SheafOfModules.stalkFunctor (structureSheafOfRings.{u} X.toRingedSpace) y).Additive :=
  RingedSpace.additive_stalkFunctor X.toRingedSpace y

/-- The stalk functor of modules on a scheme is left exact. -/
public instance preservesFiniteLimits_stalkFunctor_scheme :
    PreservesFiniteLimits
      (SheafOfModules.stalkFunctor (structureSheafOfRings.{u} X.toRingedSpace) y) :=
  RingedSpace.preservesFiniteLimits_stalkFunctor X.toRingedSpace y

/-- The stalk functor of modules on a scheme is right exact. -/
public instance preservesFiniteColimits_stalkFunctor_scheme :
    PreservesFiniteColimits
      (SheafOfModules.stalkFunctor (structureSheafOfRings.{u} X.toRingedSpace) y) :=
  RingedSpace.preservesFiniteColimits_stalkFunctor X.toRingedSpace y

/-- The composite computing the left-hand side of the comparison is additive. -/
public instance additive_scalarRestriction_comp_stalkFunctor :
    (scalarRestriction f ⋙
      SheafOfModules.stalkFunctor
        (structureSheafOfRings.{u}
          (RingedSpace.inverseImage S.toRingedSpace f.base)) y).Additive :=
  inferInstance

/-- The composite computing the left-hand side of the comparison preserves finite limits. -/
public instance preservesFiniteLimits_scalarRestriction_comp_stalkFunctor :
    PreservesFiniteLimits
      (scalarRestriction f ⋙
        SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u}
            (RingedSpace.inverseImage S.toRingedSpace f.base)) y) :=
  CategoryTheory.Limits.comp_preservesFiniteLimits _ _

/-- The composite computing the left-hand side of the comparison preserves finite colimits. -/
public instance preservesFiniteColimits_scalarRestriction_comp_stalkFunctor :
    PreservesFiniteColimits
      (scalarRestriction f ⋙
        SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u}
            (RingedSpace.inverseImage S.toRingedSpace f.base)) y) :=
  CategoryTheory.Limits.comp_preservesFiniteColimits _ _

/-- The composite computing the right-hand side of the comparison is additive, because it is
isomorphic to the left-hand one. -/
public instance additive_stalkFunctor_comp_restrictScalars :
    (SheafOfModules.stalkFunctor (structureSheafOfRings.{u} X.toRingedSpace) y ⋙
      ModuleCat.restrictScalars.{u}
        (SemilinearStalk.ringStalkMap
          (inverseImageRingToStructure f).hom y).hom).Additive :=
  Functor.additive_of_iso (stalkFunctorScalarRestrictionIso f y)

/-- The composite computing the right-hand side of the comparison preserves finite limits,
because it is isomorphic to the left-hand one. -/
public instance preservesFiniteLimits_stalkFunctor_comp_restrictScalars :
    PreservesFiniteLimits
      (SheafOfModules.stalkFunctor (structureSheafOfRings.{u} X.toRingedSpace) y ⋙
        ModuleCat.restrictScalars.{u}
          (SemilinearStalk.ringStalkMap (inverseImageRingToStructure f).hom y).hom) :=
  CategoryTheory.Limits.preservesFiniteLimits_of_natIso (stalkFunctorScalarRestrictionIso f y)

/-- The composite computing the right-hand side of the comparison preserves finite colimits,
because it is isomorphic to the left-hand one. -/
public instance preservesFiniteColimits_stalkFunctor_comp_restrictScalars :
    PreservesFiniteColimits
      (SheafOfModules.stalkFunctor (structureSheafOfRings.{u} X.toRingedSpace) y ⋙
        ModuleCat.restrictScalars.{u}
          (SemilinearStalk.ringStalkMap (inverseImageRingToStructure f).hom y).hom) :=
  CategoryTheory.Limits.preservesFiniteColimits_of_natIso (stalkFunctorScalarRestrictionIso f y)

section Derived

variable [HasDerivedCategory.{d} (OXMod.{u, u} X.toRingedSpace)]
  [HasDerivedCategory.{d'} (OXMod.{u, u} (RingedSpace.inverseImage S.toRingedSpace f.base))]
  [HasDerivedCategory.{e} (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
    (structureSheafOfRings.{u} (RingedSpace.inverseImage S.toRingedSpace f.base)).obj y))]

/-- The derived stalk of restriction of scalars along `f^{-1}𝒪_S ⟶ 𝒪_X`. Taking the stalk at
`y` after reading an `𝒪_X`-module over `f^{-1}𝒪_S` is taking the stalk at `y` and reading it over
`(f^{-1}𝒪_S)_y` along the induced map of stalk rings, in the derived categories. -/
public def derivedStalkFunctorScalarRestrictionIso :
    (scalarRestriction f ⋙
        SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u}
            (RingedSpace.inverseImage S.toRingedSpace f.base)) y).mapDerivedCategory ≅
      (SheafOfModules.stalkFunctor (structureSheafOfRings.{u} X.toRingedSpace) y ⋙
        ModuleCat.restrictScalars.{u}
          (SemilinearStalk.ringStalkMap
            (inverseImageRingToStructure f).hom y).hom).mapDerivedCategory :=
  DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
    (stalkFunctorScalarRestrictionIso f y)

/-- The derived stalk of a derived restriction of scalars is computed in two steps. The
descent to derived categories of `scalarRestriction f` followed by the stalk functor is
`AlgebraicGeometry.Scheme.Hom.derivedScalarRestriction` followed by the derived stalk functor. -/
public def derivedScalarRestrictionCompDerivedStalkIso :
    (scalarRestriction f ⋙
        SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u}
            (RingedSpace.inverseImage S.toRingedSpace f.base)) y).mapDerivedCategory ≅
      derivedScalarRestriction f ⋙
        (SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u}
            (RingedSpace.inverseImage S.toRingedSpace f.base)) y).mapDerivedCategory :=
  DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso
    (scalarRestriction f)
    (SheafOfModules.stalkFunctor
      (structureSheafOfRings.{u} (RingedSpace.inverseImage S.toRingedSpace f.base)) y)

end Derived

end AlgebraicGeometry.Scheme.Hom
