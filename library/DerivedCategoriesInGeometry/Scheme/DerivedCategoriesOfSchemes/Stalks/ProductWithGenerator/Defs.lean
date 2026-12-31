/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapLocal
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.MoreOnAlgebra.Tor.CohomologyProduct

/-!
# Products with a free generator of the cohomology

## Main definitions

* `RingTheory.TorProducts.product`: the product `Hⁱ(X) × Hʲ(B) → Hⁱ⁺ʲ(X ⊗ᴸ B)`.
* `RingTheory.TorProducts.extendClass`: the map `Hⁱ(X) → Hⁱ(X ⊗ᴸ_A A')` for a ring homomorphism
  `A → A'`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct DerivedCategory
  CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open RingTheory.TorIndependence (totalDerivedExtensionScalarsAdjunction)
open DCAG.TorAmplitudeTriangle (DerivedCat)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace RingTheory.TorProducts

section Generator

variable {A : Type u} [CommRing A]

/-- The product `Hⁱ(X) × Hʲ(B) → Hⁱ⁺ʲ(X ⊗ᴸ B)` ([Stacks, Tag 068G]). -/
def product (X B : DerivedCat A) (i j : ℤ) : (homologyFunctor (ModuleCat.{u} A) i).obj X →ₗ[A]
    (homologyFunctor (ModuleCat.{u} A) j).obj B →ₗ[A]
      (homologyFunctor (ModuleCat.{u} A) (i + j)).obj
        (((canonicalDerivedTensorProductFunctor A).obj X).obj B) :=
  TensorProduct.curry (cohomologyTensorProduct X B i j).map.hom

end Generator

section Extension

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)

/-- The map `Hⁱ(X) → Hⁱ(X ⊗ᴸ_R A)`, `x ↦ x ⊗ 1`, for a ring homomorphism from `R` to `A`: the
cohomology of the unit of the adjunction with restriction of scalars. -/
def extendClass (X : DerivedCat R) (i : ℤ) : (homologyFunctor (ModuleCat.{u} R) i).obj X →ₛₗ[f]
    (homologyFunctor (ModuleCat.{u} A) i).obj
      ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj X) :=
  (ModuleCat.semilinearMapAddEquiv f _ _).symm
    ((homologyFunctor (ModuleCat.{u} R) i).map
      ((totalDerivedExtensionScalarsAdjunction f).unit.app X) ≫
      ((ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryHomologyFunctorIso i).hom.app _)

end Extension

end RingTheory.TorProducts
