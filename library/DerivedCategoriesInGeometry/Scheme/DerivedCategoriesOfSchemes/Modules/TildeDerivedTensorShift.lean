/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.TildeDerivedTensor
public import Preliminaries.DerivedCategories.Functors.BifunctorTransportRight

/-!
# The associated sheaf of a derived tensor product, in the second variable

For a commutative ring `A` and `X` in `D(A)`, the isomorphism `(X ⊗ᴸ_A Y)~ ≅ X~ ⊗ᴸ Y~` of
`DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.TildeDerivedTensor` commutes
with the shifts of
`Y`.

## Main definitions

* `AlgebraicGeometry.tildeDerivedTensorRightHom`: the isomorphism, as a morphism of functors of `Y`.

## Main results

* `AlgebraicGeometry.instCommShiftTildeDerivedTensorRightHom`: it commutes with the shifts.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
-/

@[expose] public section

open CategoryTheory CochainComplex.DerivedTensor

universe u

noncomputable section

namespace AlgebraicGeometry

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (A : CommRingCat.{u}) (X : DerivedCategory (ModuleCat.{u} A))

/-- For `X` in `D(A)`, the isomorphism `(X ⊗ᴸ_A Y)~ ≅ X~ ⊗ᴸ Y~` as a morphism of functors of `Y`. -/
def tildeDerivedTensorRightHom :
    (canonicalDerivedTensorProductFunctor A).obj X ⋙ specDerivedTilde A ⟶
      specDerivedTilde A ⋙ (specDerivedTensor A).obj ((specDerivedTilde A).obj X) :=
  DerivedCategory.bifunctorTransportRight (derivedTensorToTotalBifunctor A)
    (specDerivedTensorToTotal A) (specTilde A).mapDerivedCategoryFactors
    (specTildeTensorComplexIso A) (exists_resolution_isIso_flipAt A) X

variable {A X} in
/-- The component at `Y` of the morphism `(X ⊗ᴸ_A Y)~ ⟶ X~ ⊗ᴸ Y~`, for fixed `X`, is the component
at `X` of the isomorphism `tildeDerivedTensorIso A Y`. -/
lemma tildeDerivedTensorRightHom_app (Y : DerivedCategory (ModuleCat.{u} A)) :
    (tildeDerivedTensorRightHom A X).app Y = (tildeDerivedTensorIso A Y).hom.app X :=
  rfl

/-- The isomorphism `(X ⊗ᴸ_A Y)~ ≅ X~ ⊗ᴸ Y~` commutes with the shifts of `Y`. -/
instance instCommShiftTildeDerivedTensorRightHom :
    NatTrans.CommShift (tildeDerivedTensorRightHom A X) ℤ :=
  DerivedCategory.commShift_bifunctorTransportRight (derivedTensorToTotalBifunctor A)
    (specDerivedTensorToTotal A) (specTilde A).mapDerivedCategoryFactors
    (specTildeTensorComplexIso A) (exists_resolution_isIso_flipAt A) X

end AlgebraicGeometry
