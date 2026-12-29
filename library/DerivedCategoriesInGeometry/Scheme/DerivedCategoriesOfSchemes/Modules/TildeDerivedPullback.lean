/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.TildeDerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentStandardModel

/-!
# The derived pullback between affine schemes

Let `φ : A ⟶ B` be a homomorphism of commutative rings.  For `X` in `D(A)` the derived pullback of
`X~` along `Spec φ` is `(B ⊗ᴸ_A X)~`, naturally in `X` (AxiomMath,
`AlgebraicGeometry.StandardModel.affinePullbackComparison`, Stacks 08DW).  This file states the
isomorphism for the functor `AlgebraicGeometry.specTilde`.

## Main definitions

* `AlgebraicGeometry.specDerivedPullback`: the derived pullback along `Spec φ`.
* `AlgebraicGeometry.tildeDerivedPullbackIso`: the isomorphism.

## References

* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace AlgebraicGeometry

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {A B : CommRingCat.{u}} (φ : A ⟶ B)

/-- The derived pullback along `Spec φ` (AxiomMath, Stacks 079W). An abbreviation, so that
AxiomMath's results on it apply. -/
abbrev specDerivedPullback : DerivedCategory (SpecModules A) ⥤ DerivedCategory (SpecModules B) :=
  StandardModel.specDerivedPullback φ

/-- For `X` in `D(A)`, the isomorphism from the derived pullback of `X~` along `Spec φ` to the
associated complex of sheaves of the derived extension of scalars of `X` along `φ`, natural in
`X`. -/
def tildeDerivedPullbackIso :
    specDerivedTilde A ⋙ specDerivedPullback φ ≅
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          φ.hom).functor ⋙ specDerivedTilde B :=
  StandardModel.affinePullbackComparison A B φ

end AlgebraicGeometry
