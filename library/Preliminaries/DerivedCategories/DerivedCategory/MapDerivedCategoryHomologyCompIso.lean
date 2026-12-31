/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategoryHomologyCompIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactDerivedHomologyComposition
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomologyCompare

/-!
# "An exact functor commutes with `Hⁿ`" against composition and against an isomorphism

An exact additive functor `F` between abelian categories with derived categories commutes with
the degree-`n` cohomology of the derived category, and the project carries four copies of that
comparison: `CategoryTheory.Functor.mapDerivedCategoryHomologyIso`,
`CategoryTheory.Functor.mapDerivedCategoryHomologyFunctorIso`,
`DCAG.Cohomology.SupportedComplexes.exactFunctorDerivedHomologyIso` — these three already
identified with each other — and `DCAG.DerivedFunctor.derivedHomologyIso`.  This file
identifies the fourth with the first three, and uses the identification to carry two structural
laws across:

* the comparison is compatible with **composition** of exact functors, which is
  `DCAG.DerivedFunctor.derivedHomologyIso_comp_hom_app` read through
  `DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso`;
* the comparison is compatible with an **isomorphism** of exact functors, read through
  `DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso`.

Together the two laws compute the degree-`n` cohomology of any isomorphism of derived functors
assembled out of those two constructions, such as
`DCAG.Cohomology.ModulePushforwardComparison.derivedModulePushforwardCompToSheafIso`.

## Main results

* `CategoryTheory.Functor.mapDerivedCategoryHomologyFunctorIso_hom_app_Q`: the comparison at the
  image of a cochain complex, in terms of the two canonical factorizations and
  `CategoryTheory.ShortComplex.mapHomologyIso`.

## Implementation notes

Both laws are proved first as equalities of natural transformations out of
`F.mapDerivedCategory ⋙ Hⁿ` and then evaluated at an object: a natural transformation out of a
derived category is determined by its restriction along `DerivedCategory.Q`
(`CategoryTheory.Localization.natTrans_ext`), and that is the only way in.  On the image of
`DerivedCategory.Q` every comparison involved has a closed form, and what is left is the
corresponding statement on cochain complexes — for composition
`DCAG.DerivedFunctor.complexHomologyIso_comp_hom_app`, and for an isomorphism Mathlib's
`CategoryTheory.ShortComplex.homologyMap_mapNatTrans`.

**No `@[stacks ...]` attribute is attached to any declaration here.**
-/

@[expose] public noncomputable section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Category Limits

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

namespace CategoryTheory.Functor

/-! ### Formal cancellations -/

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]

section OneFunctor

variable (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **The comparison `Hⁿ(F(K)) ≅ F(Hⁿ(K))` at the image of a cochain complex.**  It is
`CategoryTheory.ShortComplex.mapHomologyIso` on the short complex computing the degree-`n`
homology, read across the factorization of the degreewise action of `F` and the two
factorizations of the cohomology functors through the category of complexes. -/
theorem mapDerivedCategoryHomologyFunctorIso_hom_app_Q (n : ℤ) (P : CochainComplex C₁ ℤ) :
    (F.mapDerivedCategoryHomologyFunctorIso n).hom.app (DerivedCategory.Q.obj P) =
      (DerivedCategory.homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.hom.app P) ≫
        (DerivedCategory.homologyFunctorFactors C₂ n).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        ((P.sc n).mapHomologyIso F).hom ≫
        F.map ((DerivedCategory.homologyFunctorFactors C₁ n).inv.app P) := by
  have h : (F.mapDerivedCategoryHomologyFunctorIso n).hom.app (DerivedCategory.Q.obj P) =
      (DerivedCategory.homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.hom.app P) ≫
        ((DerivedCategory.homologyFunctorFactors C₂ n).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
          (F.mapHomologicalComplexHomologyFunctorIso n).hom.app P) ≫
        F.map ((DerivedCategory.homologyFunctorFactors C₁ n).inv.app P) := by
    simp [mapDerivedCategoryHomologyFunctorIso, lifting_iso_mapDerivedCategory,
      DerivedCategory.liftingHomologyFunctor_iso]
  exact h.trans (whisker_eq _ (Category.assoc _ _ _))

end OneFunctor

end CategoryTheory.Functor

end
