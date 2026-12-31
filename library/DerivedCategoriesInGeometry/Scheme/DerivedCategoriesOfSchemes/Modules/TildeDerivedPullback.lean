/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.KFlat.TildeStalkKFlat
public import SchemeTheory.Schemes.QuasiCoherent.AffineTildeComplexes
public import SchemeTheory.CohomologyOfSchemes.CompactOpenInduction.Basic
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.TildeDerivedTensor

/-!
# The derived pullback between affine schemes

Let `φ : A ⟶ B` be a homomorphism of commutative rings.  For `X` in `D(A)` the derived pullback of
`X~` along `Spec φ` is `(B ⊗ᴸ_A X)~`, naturally in `X` (AxiomMath,
`AlgebraicGeometry.affinePullbackComparison`, Stacks 08DW).  This file states the
isomorphism for the functor `AlgebraicGeometry.specTilde`.

## Main definitions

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

/-- The derived pullback along `Spec φ`, between the derived categories of `SpecModules`. It is
reducible, for the instances of `specDerivedPullback`. -/
abbrev SpecModules.derivedPullback :
    DerivedCategory (SpecModules A) ⥤ DerivedCategory (SpecModules B) :=
  specDerivedPullback φ

/-- For `X` in `D(A)`, the isomorphism from the derived pullback of `X~` along `Spec φ` to the
associated complex of sheaves of the derived extension of scalars of `X` along `φ`, natural in
`X`. -/
def tildeDerivedPullbackIso :
    specDerivedTilde A ⋙ SpecModules.derivedPullback φ ≅
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          φ.hom).functor ⋙ specDerivedTilde B :=
  AlgebraicGeometry.affinePullbackComparison A B φ

end AlgebraicGeometry
