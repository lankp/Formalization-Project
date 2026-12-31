/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedDerivedPullbackQuasicoherent

/-!
# The complex of a module on a scheme, on the algebraic space it represents

Let `T` be a scheme and `ε^*` the functor from modules on the Zariski site of `T` to modules on the
small étale site of the algebraic space represented by `T`.  This file defines the complex `ε^*L[0]`
of a module `L` on `T`; it holds definitions only.

## Main definitions

* `AlgebraicGeometry.Space.representedModuleSingle`: the complex `ε^*L[0]`.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The complex on the algebraic space represented by a scheme `T` associated with a module `L` on
`T`: the associated module `ε^*L` on the small étale site, in degree zero. -/
def representedModuleSingle (T : BigFppfOver B S hS)
    (L : ((BigFppfOver.toScheme B S hS).obj T).Modules) :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (schemeSpace T))) :=
  (DerivedCategory.singleFunctor _ 0).obj
    ((representedAssociatedModule B S hS T (schemeSpace T).property).obj L)

end AlgebraicGeometry.Space
