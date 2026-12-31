/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedTensorPowersPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import Preliminaries.CohomologyOnSites.DerivedPullback.BoundedAbovePreservation
public import Preliminaries.CohomologyOnSites.PseudoCoherent.DerivedTensorProduct
public import Preliminaries.DerivedCategories.CompactObjects.ThickSubcategory
public import Preliminaries.ModulesOnSites.Sheaf.ConstantSheafHom
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent

/-!
# Perfect and pseudo-coherent objects are closed under the derived tensor product

On an algebraic space `X`, the derived tensor product of AxiomMath's
`AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj` (Stacks 09JB) is
`AlgebraicSpace.tensorObj` (`tensorObj_eq`, by `rfl`:
`DCAG.SheafOfModules.derivedTensorProductFunctor` of the small étale ringed site is, by `abbrev`,
the body of `smallEtaleDerivedTensor`), so perfect objects of `D(X)` are closed under `⊗^L`
(`perf_tensorObj`).  So are the pseudo-coherent objects, by AxiomMath's theorem for ringed sites
(Stacks 09J9).

## Main results

* `tensorObj_eq`: AxiomMath's derived tensor product is `AlgebraicSpace.tensorObj`.
* `perf_tensorObj`: `E ⊗^L E'` is perfect for `E`, `E'` perfect (Stacks 09JB).
* `isPseudoCoherent_tensorObj`: `E ⊗^L E'` is pseudo-coherent for `E`, `E'` pseudo-coherent
  (Stacks 09J9).

## References

* [Stacks Project, Tag 09J9](https://stacks.math.columbia.edu/tag/09J9)
* [Stacks Project, Tag 09JB](https://stacks.math.columbia.edu/tag/09JB)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyQuasiPerfect

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
-- As in AxiomMath's `Spaces/Perfect/RelativelyPerfectDerivedTensor`: this instance reaches
-- sheafification on a slice of the small étale site through universes that do not unify.
attribute [-instance] DCAG.ConstantSheaf.hasWeakSheafify_addCommGrp_of_univLE
attribute [local instance] RingedSite.sliceRestrictionPreservesFiniteLimits
  RingedSite.sliceRestrictionPreservesFiniteColimits

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The tensor product of `AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj` is
`AlgebraicSpace.tensorObj`. -/
theorem tensorObj_eq (X : AlgebraicSpaces B S hS) (E E' : D B S hS X) :
    (((DCAG.SheafOfModules.derivedTensorProductFunctor
        (smallEtaleRingedSite B S hS X.1 X.2)).obj E).obj E') = tensorObj E E' :=
  rfl

/-- Perfect objects are closed under `⊗^L`, from Stacks 09JB
(`AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj`). -/
theorem perf_tensorObj {X : AlgebraicSpaces B S hS} {E E' : D B S hS X}
    (hE : Perf X E) (hE' : Perf X E') : Perf X (tensorObj E E') :=
  Space.isPerfect_derivedTensorProductFunctor_obj_obj E E' hE hE'

/-- Pseudo-coherent objects are closed under `⊗^L`: AxiomMath's
`DCAG.SheafOfModules.DerivedTensorProduct.isPseudoCoherent_tensor` (Stacks 09J9) for the
small étale site of `X`. -/
theorem isPseudoCoherent_tensorObj {X : AlgebraicSpaces B S hS} {E E' : D B S hS X}
    (hE : AlgebraicSpace.IsPseudoCoherent X E) (hE' : AlgebraicSpace.IsPseudoCoherent X E') :
    AlgebraicSpace.IsPseudoCoherent X (tensorObj E E') :=
  DCAG.SheafOfModules.DerivedTensorProduct.isPseudoCoherent_tensor _
    (smallEtaleDerivedTensorProduct B S hS X)
    (fun W ↦ DCAG.SheafOfModules.canonicalDerivedTensorProduct
      ((smallEtaleRingedSite B S hS X.1 X.2).over W)) _ _ hE hE'

end DCAG.RelativelyQuasiPerfect
