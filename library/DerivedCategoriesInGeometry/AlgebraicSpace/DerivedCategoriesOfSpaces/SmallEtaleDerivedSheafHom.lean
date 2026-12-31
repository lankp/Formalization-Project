/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom

/-!
# The double dual of a perfect object of the derived category of an algebraic space

AxiomMath's `AlgebraicGeometry.Space.smallEtaleDerivedBidualIso` is an isomorphism
`(E^∨)^∨ ≅ E` for a perfect object `E` of `D(𝒪_X)`.  Under the derived equivalence with the model
by which the derived dual is defined, it is the inverse of the bidual morphism of the model.

## Main results

* `AlgebraicGeometry.Space.smallEtaleModelDerivedEquivalence_functor_map_bidualIso_hom`: the image
  of `(E^∨)^∨ ≅ E` under the derived equivalence.
-/

public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] hasMapBifunctor_sheafTensor_smallEtaleModel

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- The derived equivalence with the model sends `(E^∨)^∨ ≅ E`, for `E` perfect, to the
identifications of the duals followed by the inverse of the bidual morphism of the model. -/
theorem smallEtaleModelDerivedEquivalence_functor_map_bidualIso_hom
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E) :
    (smallEtaleModelDerivedEquivalence B S hS X).functor.map
          (smallEtaleDerivedBidualIso B S hS X E hE).hom ≫
        RingedSite.derivedBidual (smallEtaleModelRingedSite B S hS X.1 X.2)
          (DCAG.SheafOfModules.canonicalDerivedTensorProduct
            (smallEtaleModelRingedSite B S hS X.1 X.2))
          ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj E) =
      (smallEtaleModelDerivedDualIso B S hS X (smallEtaleDerivedDual B S hS X E)).hom ≫
        ((RingedSite.derivedSheafHomBifunctor (smallEtaleModelRingedSite B S hS X.1 X.2)).map
          (smallEtaleModelDerivedDualIso B S hS X E).inv.op).app
            (RingedSite.derivedStructureSheaf (smallEtaleModelRingedSite B S hS X.1 X.2)) := by
  have := RingedSite.isIso_derivedBidual_of_isPerfect (smallEtaleModelRingedSite B S hS X.1 X.2)
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct
      (smallEtaleModelRingedSite B S hS X.1 X.2))
    ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj E)
    (isPerfect_smallEtaleModelDerivedEquivalence_functor_obj B S hS X E hE)
  simp [smallEtaleDerivedBidualIso]

end AlgebraicGeometry.Space
