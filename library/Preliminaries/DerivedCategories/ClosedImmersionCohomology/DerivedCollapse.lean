/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersionCohomology/DerivedCollapse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionComparisonIso
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison

/-!
# Right derived functors of a composition with an exact functor

Let `F : A ⥤ B` and `G : B ⥤ D` be additive functors of abelian categories such that `F` maps
injective objects to right `G`-acyclic objects. Then `R(G ∘ F) ≅ RG ∘ RF`, and
`Rⁿ(G ∘ F) ≅ Rⁿ G ∘ F` if `F` is exact.

## Main results

* `DCAG.Cohomology.AcyclicCollapse.isIso_derivedComposition`: the morphism
  `R(G ∘ F) ⟶ RG ∘ RF` on bounded below derived categories is an isomorphism.
* `DCAG.Cohomology.AcyclicCollapse.rightDerivedCompIsoOfAcyclic`: the isomorphism
  `(F ⋙ G).rightDerived n ≅ F ⋙ G.rightDerived n` for `F` exact.

## References

* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 05T2](https://stacks.math.columbia.edu/tag/05T2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.AcyclicCollapse

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Abelian A] [Abelian B] [Abelian D]
  [EnoughInjectives A] [EnoughInjectives B]
  (F : A ⥤ B) (G : B ⥤ D) [F.Additive] [G.Additive]

/-- If `F` maps injective objects to right `G`-acyclic objects, then the morphism
`R(G ∘ F) ⟶ RG ∘ RF` on bounded below derived categories is an isomorphism
([Stacks, Tag 015M]). -/
theorem isIso_derivedComposition
    (hac : ∀ I : A, Injective I → G.rightAcyclic (F.obj I)) :
    IsIso (Functor.rightDerivedFunctorPlusComp F G) :=
  (Functor.isIso_iff_rightAcyclic_obj_injective _ _ (Functor.rightDerivedFunctorPlusComp F G)
    (Functor.rightDerivedFunctorPlusComp_fac F G)).2 hac

/-- For `F` exact, `RF(X[0]) ≅ F(X)[0]`, naturally in the object `X`. -/
noncomputable def singleFunctorIso [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    DerivedCategory.Plus.singleFunctor A 0 ⋙ F.rightDerivedFunctorPlus ≅
      F ⋙ DerivedCategory.Plus.singleFunctor B 0 :=
  have : F.PreservesHomology := Functor.preservesHomologyOfExact F
  have : IsIso F.rightDerivedFunctorPlusUnith :=
    Functor.isIso_rightDerivedFunctorPlusUnit_of_preservesHomology F
  Functor.isoWhiskerRight (Functor.singleFunctorPlusIsoCompQh 0) F.rightDerivedFunctorPlus ≪≫
    Functor.isoWhiskerLeft (HomotopyCategory.Plus.singleFunctor A 0)
      (asIso F.rightDerivedFunctorPlusUnith).symm ≪≫
    Functor.mapSingleFunctorCompQhIso F

/-- If `F` is exact and maps injective objects to right `G`-acyclic objects, then
`Rⁿ(G ∘ F) ≅ Rⁿ G ∘ F`. -/
noncomputable def rightDerivedCompIsoOfAcyclic
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hac : ∀ I : A, Injective I → G.rightAcyclic (F.obj I)) (n : ℕ) :
    (F ⋙ G).rightDerived n ≅ F ⋙ G.rightDerived n :=
  have _ : IsIso (Functor.rightDerivedFunctorPlusComp F G) := isIso_derivedComposition F G hac
  (DCAG.Cohomology.HigherDirectImagePresheaf.derivedPlusToStandard (F ⋙ G) n).symm ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor A 0)
      (Functor.isoWhiskerRight (asIso (Functor.rightDerivedFunctorPlusComp F G))
        (DerivedCategory.Plus.homologyFunctor D (n : ℤ))) ≪≫
    Functor.isoWhiskerRight (singleFunctorIso F)
      (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D (n : ℤ)) ≪≫
    Functor.isoWhiskerLeft F
      (DCAG.Cohomology.HigherDirectImagePresheaf.derivedPlusToStandard G n)

end DCAG.Cohomology.AcyclicCollapse

end
