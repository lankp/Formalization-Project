/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/
ExtendedHomologyDelta.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.RightDerivedFunctorComparison

/-!
# The derived functor on an object, computed by an injective resolution

Let `F : A ⥤ B` be an additive functor and `I` an injective resolution of `M`.

## Main definitions

* `derivedPlusResolutionIso F I`: `RF(M[0])` is the image of the complex `F(I)` in `D⁺(B)`.
* `resolutionDerivedComparison F I`: the same isomorphism in `D(B)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace
open DCAG.Cohomology.HigherDirectImagePresheaf

namespace DCAG.Cohomology.HigherDirectImagePresheaf

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]

section Comparison

variable [HasDerivedCategory A] [EnoughInjectives A] {M : A}

/-- **`RF(M[0])` is `F(I)` in `D⁺(B)`**, for an injective resolution `I` of `M`: the comparison of
`M` with `I`, followed by the inverse of the unit of `RF` at `I`. -/
noncomputable def derivedPlusResolutionIso (I : InjectiveResolution M) :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj M) ≅
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
        ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)) :=
  F.rightDerivedFunctorPlus.mapIso (resolutionDerivedIso I) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)))).symm

/-- **`RF(M[0])` is `F(I)` in `D(B)`**, for an injective resolution `I` of `M`: the image of
`derivedPlusResolutionIso` under the inclusion of `D⁺(B)`. -/
noncomputable def resolutionDerivedComparison (I : InjectiveResolution M) :
    DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor A 0).obj M)) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (I.cocomplex.extend ComplexShape.embeddingUpNat)) :=
  DerivedCategory.Plus.ι.mapIso (derivedPlusResolutionIso F I) ≪≫
    (DerivedCategory.quotientCompQhIso B).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (I.cocomplex.extend ComplexShape.embeddingUpNat))

/-- The two factors of `resolutionDerivedComparison`. -/
theorem resolutionDerivedComparison_hom (I : InjectiveResolution M) :
    (resolutionDerivedComparison F I).hom =
      DerivedCategory.Plus.ι.map (derivedPlusResolutionIso F I).hom ≫
        ((DerivedCategory.quotientCompQhIso B).app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (I.cocomplex.extend ComplexShape.embeddingUpNat))).hom := rfl

/-- The two factors of the inverse of `resolutionDerivedComparison`. -/
theorem resolutionDerivedComparison_inv (I : InjectiveResolution M) :
    (resolutionDerivedComparison F I).inv =
      ((DerivedCategory.quotientCompQhIso B).app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (I.cocomplex.extend ComplexShape.embeddingUpNat))).inv ≫
        DerivedCategory.Plus.ι.map (derivedPlusResolutionIso F I).inv := rfl

end Comparison

end DCAG.Cohomology.HigherDirectImagePresheaf

end
