/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GenericRationalFunctions
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralDominantMorphism
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.NumericalIntersection
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.RepresentedQuasicoherentCohomologyComparison
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeConditionComparisons
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedTwistedCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import AlgebraicSpaceTheory.ResolutionOfSurfacesRevisited.Spaces.RegularAlterationImpliedProperties
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedTensorSingle
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedModuleSingle.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedDerivedPullbackQuasicoherent
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoverOfSize
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerCongr
public import Preliminaries.SheavesOfModules.PicardGroup.Pullback
public import SchemeTheory.Varieties.TwistedSheaf.EulerPolynomialProper

/-!
# Invertible modules on a scheme and on the algebraic space it represents

Let `T` be a scheme and `ε^*` the functor from modules on the Zariski site of `T` to modules on the
small étale site of the algebraic space represented by `T`. For a module `L` on `T` let `ε^*L[0]` be
the associated complex. For invertible modules `L ↦ ε^*L[0]` carries tensor products to derived
tensor products and pullbacks along morphisms of schemes to derived pullbacks, as `ε^*L` is then
invertible, hence flat.

## Main definitions

* `AlgebraicGeometry.Space.representedModuleSingleUnitIso`: `ε^*𝒪_T[0]` is the structure sheaf.
* `AlgebraicGeometry.Space.representedModuleSingleTensorIso`: `ε^*(L ⊗ N)[0]` for `N` invertible.
* `AlgebraicGeometry.Space.representedModuleSinglePullbackIso`: `Lg^*(ε^*L[0]) ≅ ε^*(g^*L)[0]` for
  `L` invertible.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 03LC](https://stacks.math.columbia.edu/tag/03LC)

## Tags

invertible sheaf, algebraic space, small étale site, derived tensor product, derived pullback
-/

@[expose] public noncomputable section

open CategoryTheory
open AlgebraicGeometry.Scheme (ringCatIsSheaf)

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (T : BigFppfOver B S hS)

/-- The complex associated with a module `L` on `T` is the module `ε^*L` in degree zero. -/
theorem representedModuleSingle_eq (L : ((BigFppfOver.toScheme B S hS).obj T).Modules) :
    representedModuleSingle T L =
      (DerivedCategory.singleFunctor (SheafOfModules.{u}
        (ringedToposStructureRingSheaf B S hS (schemeSpace T))) 0).obj
        ((representedAssociatedModule B S hS T (schemeSpace T).property).obj L) :=
  rfl

/-- The associated module of an invertible module on a scheme is flat. -/
theorem isFlat_representedAssociatedModule_of_isInvertible
    (L : ((BigFppfOver.toScheme B S hS).obj T).Modules)
    (hL : DCAG.SheafOfModules.IsInvertible ((BigFppfOver.toScheme B S hS).obj T).presheaf
      (ringCatIsSheaf _) L) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS (schemeSpace T)).O)
      ((representedAssociatedModule B S hS T (schemeSpace T).property).obj L) :=
  (DCAG.SheafOfModules.FlatCoproduct.isFlat_iff_exactFunctor_sheafTensor _ _).2
    (DCAG.SheafOfModules.isFlat_of_isInvertible_ringedSite
      (smallEtaleRingedSite B S hS (schemeSpace T).1 (schemeSpace T).2).O _ _
      (isInvertible_representedSmallEtaleModuleEquivalence_functor_obj_associatedModule
        B S hS T L hL))

/-- The complex associated with the structure sheaf is the structure sheaf. -/
def representedModuleSingleUnitIso :
    representedModuleSingle T (SheafOfModules.unit _) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (schemeSpace T))) :=
  (DerivedCategory.singleFunctor _ 0).mapIso (representedAssociatedModuleUnitIso B S hS T)

/-- The complex associated with `L ⊗ N`, for `N` invertible, is the derived tensor product. -/
def representedModuleSingleTensorIso (L N : ((BigFppfOver.toScheme B S hS).obj T).Modules)
    (hN : DCAG.SheafOfModules.IsInvertible ((BigFppfOver.toScheme B S hS).obj T).presheaf
      (ringCatIsSheaf _) N) :
    representedModuleSingle T
        (DCAG.SheafOfModules.schemeTensor ((BigFppfOver.toScheme B S hS).obj T) L N) ≅
      ((smallEtaleDerivedTensor B S hS (schemeSpace T)).obj (representedModuleSingle T L)).obj
        (representedModuleSingle T N) :=
  (DerivedCategory.singleFunctor _ 0).mapIso (representedAssociatedModuleTensorIso B S hS T L N) ≪≫
    (smallEtaleDerivedTensorSingleIso (schemeSpace T) _ _
      (isFlat_representedAssociatedModule_of_isInvertible T N hN)).symm

/-- The derived pullback of the complex associated with an invertible module along a morphism of
schemes is the complex associated with its pullback. -/
def representedModuleSinglePullbackIso {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
    (L : ((BigFppfOver.toScheme B S hS).obj T).Modules)
    (hL : DCAG.SheafOfModules.IsInvertible ((BigFppfOver.toScheme B S hS).obj T).presheaf
      (ringCatIsSheaf _) L) :
    (smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).obj
        (representedModuleSingle T L) ≅
      representedModuleSingle T'
        ((Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g)).obj L) :=
  smallEtaleDerivedModulePullbackSingleIsoOfFlat (representedSpaceMap B S hS g)
      ((representedAssociatedModule B S hS T (schemeSpace T).property).obj L) 0
      (isFlat_representedAssociatedModule_of_isInvertible T L hL) ≪≫
    (DerivedCategory.singleFunctor (SheafOfModules.{u}
      (ringedToposStructureRingSheaf B S hS (schemeSpace T'))) 0).mapIso
      ((pullbackModulesIsoModulePullback B S hS (representedSpaceMap B S hS g)).app _ ≪≫
        (representedAssociatedModulePullbackFunctorIso B S hS g).app L)

end AlgebraicGeometry.Space
