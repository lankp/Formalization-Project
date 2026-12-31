/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensorDegrees

/-!
# The derived tensor product of two modules on an algebraic space

Let `M`, `L` be modules on the small étale site of an algebraic space, with `L` flat. Then
`M[0] ⊗^L L[0] ≅ (M ⊗ L)[0]`: the complex `L[0]` is K-flat, so that the derived tensor product is
computed by the total tensor product, which is concentrated in degree zero.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedTensorSingleIso`: the isomorphism.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)

## Tags

derived tensor product, flat module, algebraic space
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] hasMapBifunctor_sheafTensor_smallEtale
  hasMapBifunctor_sheafTensor_smallEtaleRingedTopos

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (X : AlgebraicSpaces B S hS)

/-- The total tensor product of two modules in degree zero is their tensor product in degree
zero. -/
def smallEtaleTensorComplexSingleIso
    (M L : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :
    ((DCAG.SheafOfModules.Tensor.tensorComplex (smallEtaleRingedSite B S hS X.1 X.2).O).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj L) ≅
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
          (smallEtaleRingedSite B S hS X.1 X.2).O).obj M).obj L) :=
  HomologicalComplex.mapBifunctorSingleSingleIso
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        (smallEtaleRingedSite B S hS X.1 X.2).O) M L 0 0 ≪≫ eqToIso (by rw [zero_add])

/-- A flat module in degree zero is a K-flat complex. -/
theorem isKFlat_smallEtale_single_of_isFlat
    (L : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
    (hL : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS X).O) L) :
    DCAG.SheafOfModules.IsKFlat (smallEtaleRingedSite B S hS X.1 X.2).O
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj L) :=
  (smallEtaleModuleKFlat_of_isStrictlyLE B S hS X
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj L) 0 fun j ↦ by
      by_cases hj : j = 0
      · subst hj
        exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso _
          (HomologicalComplex.singleObjXSelf _ _ L).symm hL
      · exact isFlat_of_isZero B S hS (HomologicalComplex.isZero_single_obj_X _ 0 L j hj)).1

/-- `M[0] ⊗^L L[0] ≅ (M ⊗ L)[0]` for a flat module `L` on an algebraic space. -/
def smallEtaleDerivedTensorSingleIso
    (M L : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
    (hL : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS X).O) L) :
    ((smallEtaleDerivedTensor B S hS X).obj ((DerivedCategory.singleFunctor _ 0).obj M)).obj
        ((DerivedCategory.singleFunctor _ 0).obj L) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
        0).obj (((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
          (smallEtaleRingedTopos B S hS X).O).obj M).obj L) :=
  ((smallEtaleDerivedTensor B S hS X).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M)).app _ ≪≫
    ((smallEtaleDerivedTensor B S hS X).obj _).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app L) ≪≫
    (smallEtaleDerivedTensorProduct B S hS X).comparisonRight _ _
      (isKFlat_smallEtale_single_of_isFlat X L hL) ≪≫
    DerivedCategory.Q.mapIso (smallEtaleTensorComplexSingleIso X M L) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm

end AlgebraicGeometry.Space
