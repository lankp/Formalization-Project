/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/InverseImageSliceTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfect
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedPullbackGeometricStalk
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperFlatSingleDegreeRankLocus
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RelativeBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SingleDegreeFreeGeometricPoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleStructureSheafPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.RelativeTorAmplitudeAffine
public import Preliminaries.ModulesOnSites.Sheaf.ExtendScalarsShortExactFree

/-!
# The tensor product on the slices of the inverse-image ringed site

For a morphism `f : X ⟶ Y` of algebraic spaces, the tensor bifunctor of sheaves of modules on each
slice of `AlgebraicGeometry.Space.inverseImageRingedSite` is additive in each variable, and its
total tensor complexes exist. `AlgebraicGeometry.Space.IsPerfectRelativeToCanonical` takes these as
instance arguments.

## Main results

* `AlgebraicGeometry.Space.sheafTensor_additive_inverseImageRingedSite_over`
* `AlgebraicGeometry.Space.sheafTensor_obj_additive_inverseImageRingedSite_over`
* `AlgebraicGeometry.Space.hasMapBifunctor_sheafTensor_inverseImageRingedSite_over`

## Implementation notes

Not global instances: instance search reaches the additivity of the slice tensor bifunctor only
through an assignment of its two module universes that it cannot solve.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  (f : X ⟶ Y)

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

/-- The tensor bifunctor of sheaves of modules on a slice of the inverse-image ringed site is
additive. -/
theorem sheafTensor_additive_inverseImageRingedSite_over (U : (inverseImageRingedSite B S hS f).C) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ((inverseImageRingedSite B S hS f).over U).O).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_additive.{u + 1, u, u, u, u} _

/-- The tensor product with a fixed sheaf of modules on a slice of the inverse-image ringed site
is additive. -/
theorem sheafTensor_obj_additive_inverseImageRingedSite_over
    (U : (inverseImageRingedSite B S hS f).C)
    (M : RingedSite.Modules.{u + 1, u, u} ((inverseImageRingedSite B S hS f).over U)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ((inverseImageRingedSite B S hS f).over U).O).obj M).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u + 1, u, u, u, u} _ M

/-- The total tensor complexes of sheaves of modules on a slice of the inverse-image ringed site
exist. -/
theorem hasMapBifunctor_sheafTensor_inverseImageRingedSite_over
    (U : (inverseImageRingedSite B S hS f).C)
    (K L : CochainComplex
      (RingedSite.Modules.{u + 1, u, u} ((inverseImageRingedSite B S hS f).over U)) ℤ) :
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ((inverseImageRingedSite B S hS f).over U).O) (ComplexShape.up ℤ) :=
  DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor.{u + 1, u, u, u, u} _ K L

end AlgebraicGeometry.Space
