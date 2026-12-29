/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/ExtendedHomologyDelta.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Category.TopCat.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOfSheaves.CechDerived.CechIsTheDerivedFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.CohomologyOfSheaves.CechDerivedEffaceability.EffaceabilityInput
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.PresheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.Categories.Abelian.DeltaFunctor.Transport
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf

/-!
# The connecting morphism of the extension of a short exact sequence of `ℕ`-indexed complexes

## Main results

The first two of the three pieces this field was once reduced to, which split along the factors
of
`DCAG.Cohomology.HigherDirectImagePresheaf.extendedHomologyIso`, are

1. the snake-lemma connecting morphism of a short exact sequence of cochain complexes against
   the connecting morphism of its distinguished triangle in the derived category —
   `DerivedCategory.homologySequenceδ_triangleOfSES` of
   `StacksFrontier.Algebra.Homology.TriangleOfSESHomology`, and
   `extendedHomologyIso` literally contains the `DerivedCategory.homologyFunctorFactors` that
   lemma is stated with;
2. compatibility of
   `DCAG.Cohomology.HigherDirectImagePresheaf.extendedHomologyTailIso` with the connecting
   morphism, i.e. the connecting morphism of the `ℤ`-extension of a short exact sequence of
   `ℕ`-indexed complexes against that of the sequence itself —
   `extendedHomologyTailIso_hom_δ`.

The passage from `D⁺(ℬ)` to `D(ℬ)` is made through the fully faithful inclusion
`DerivedCategory.Plus.ι`, which is forced: `DerivedCategory.triangleOfSESδ` lives in `D(ℬ)`, and
`extendedHomologyIso_conj_mapExtendTriangleδ` — pieces 1 and 2 — is stated with
`DerivedCategory.homologyFunctor`, so the comparison cannot be kept inside `D⁺(ℬ)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace
open DCAG.Cohomology.HigherDirectImagePresheaf

namespace DCAG.Cohomology.HigherDirectImagePresheaf

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]

/-! ### The remaining obligation, reduced to a single commuting square -/

section Comparison

variable [HasDerivedCategory A] [EnoughInjectives A] {M : A}

/-- **The derived-category half of `derivedPlusResolutionHomologyIso`, before taking
cohomology.**  It compares `RF(M[0])` with the image under `RF`'s unit of the extension of the
injective resolution `I`; `derivedPlusResolutionHomologyIso` is this isomorphism with
`DerivedCategory.Plus.homologyFunctor` applied, which holds by `rfl`
(`derivedPlusResolutionHomologyIso_hom`). -/
noncomputable def derivedPlusResolutionIso (I : InjectiveResolution M) :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj M) ≅
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
        ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)) :=
  F.rightDerivedFunctorPlus.mapIso (resolutionDerivedIso I) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.quotient A).obj (resolutionCochainPlus I)))).symm

/-- **`RF(M[0])`, read in the full derived category `D(ℬ)`, against `Q` of the degreewise
`F`-image of the extension of the injective resolution `I`.**  This is `derivedPlusResolutionIso`
pushed along the fully faithful inclusion `DerivedCategory.Plus.ι` and composed with
`DerivedCategory.quotientCompQhIso`.

The composite is given a name of its own, with its source and target written out, because the
two factors meet at an object presented as `DerivedCategory.Plus.ι.obj (Plus.Qh.obj _)` on one
side and as `DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj _)` on the other;
across that junction neither `rw` nor `simp` fires, and the index of
`DerivedCategory.quotientCompQhIso` is spelled through `HomotopyCategory.Plus.ι` unless it is
pinned here. -/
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
