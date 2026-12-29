/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/OpenImmersionRestrictionNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryFactorshQuotient
public import SchemeTheory.EtaleCohomology.DerivedEtale
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.CohomologyOfSheaves.ModulePushforwardComparison.HigherDirectImages
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChangeDerived
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionUnconditional

/-!
# Naturality of the derived-pullback-is-restriction comparison in the open subspace

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces whose pullback `f^*` of sheaves of
modules is exact — an open immersion, for instance.  Then
`DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackIsoMapDerivedCategory` identifies the left
derived pullback `Lf^*` with the functor `D(f^*)` induced degreewise.  That identification is a
comparison between two *left derived functors of the same functor*, so it is pinned down by the
universal property, and therefore it is compatible with everything else that is: in particular
with the composition isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` of Tag 0D5S.

This file records that compatibility.  Specialized to the inclusion of an open subspace `V ⊆ X`
and of an open subspace `W` of `V`, it says that the comparison for the composite inclusion is the
comparison for `V`, followed by the comparison for `W` inside `V`, followed by the degreewise
composition isomorphism — which is the *naturality in the open subspace* that
`DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackOpenRestrictionIso` was missing.  The
passage from the open-immersion spelling to the restriction-functor spelling of Tag 08BW is
`DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackOpenRestrictionIso_eq`: the restriction
comparison is the open-immersion comparison followed by the degreewise change of spelling
`DCAG.Cohomology.DerivedOpenImmersion.modulePullbackJStarIso`.

## Main definitions

* `DCAG.Homology.mapDerivedCategoryIsoOfIso`: an isomorphism of exact functors induces an
  isomorphism of the functors they induce on derived categories.

## Implementation notes

**Why the universal property, and not a diagram chase.**  All four functors in the square are
left derived functors of degreewise pullback along `f ≫ g`: two of them by Tag 0D5S and its
inputs, and the two degreewise ones because an exact functor is its own left derived functor.  A
natural transformation *into* a left derived functor is determined by its composite with the
structure map, `CategoryTheory.Functor.leftDerived_ext`; so the square commutes as soon as it
commutes after composing with the structure map of the target, and there it is the already
recorded factorization `derivedPullbackCompIsoCanonical_hom_app_comp_comparison` of
`DCAG.Cohomology.DerivedPushforwardComposition`,
together with naturality of the comparison for `f`.  No property of ringed spaces is used.

**The chase that is left is abstract.**  After the four factorizations are inserted, what remains
is an identity between two composites of six morphisms in a single category, valid for formal
reasons; it is isolated as the private `comp_chase`, stated for an arbitrary functor between
arbitrary categories, so that the remaining rewriting happens in a context with no derived
categories in it.  This is deliberate: `rewrite` on a goal that mentions
`DCAG.Homology.mapDerivedCategoryCompIso` has to re-check the motive, and that unfolds a lift
through a localization, which does not terminate inside the default heartbeat budget.

**The composition comparison is not built here.**  It used to be, out of the uniqueness of a left
derived functor; it is now
`CategoryTheory.Functor.mapDerivedCategoryCompIsoOfCompIso`, hence
`DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso` inverted and followed by the
degreewise change of functor.  What the file still owns is the *characterization*
`DCAG.Homology.mapDerivedCategoryCompIso_hom_app` — unchanged, and now read off the value
`CategoryTheory.Functor.mapDerivedCategoryCompIso_hom_app_Qh` of that one construction over
`DerivedCategory.Qh` — and the identification
`DCAG.Homology.mapDerivedCategoryCompIso_refl_eq` of the two readings, which is what lets a
square built here meet one built from the comparison over `DerivedCategory.Q`.

**Why the `Functor.Additive` instance of restriction is passed by hand.**  The implementation
notes of
`library/Preliminaries/CohomologyOfSheaves/DerivedPullback/OpenImmersionRestriction.lean` explain
that the two spellings `structureSheafRing (X.restrict U.isOpenEmbedding)` and
`ExtensionByZeroModules.resRing U (structureSheafRing X)` of the structure sheaf of an open
subspace give two routes to the `CategoryTheory.Preadditive` instance of the category of modules
on `U`, equal only at default transparency.  Instance search therefore does not find
`ExtensionByZeroModules.jStar_additive` for the spelling in which
`DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackOpenRestrictionIso` is stated, and the
instance binders of `DCAG.Homology.mapDerivedCategoryIsoOfIso` are named so that it can be
supplied as a term, where the conversion check runs at default transparency.  This is the same
crossing that file pays twice.

**No `@[stacks]` attribute.**  Nothing here is a result of the Stacks project: the content is the
universal property of a left derived functor, applied to comparisons that this development
constructs.  Tag 0D5S, which the square uses, is registered at
`DCAG.DerivedPullback.Composition.isIso_derivedPullbackCompComparisonCanonical`.

**Blocked consumers.**  The missing naturality is named as the obstruction in the implementation
notes of
`Scheme/DerivedCategoriesOfSchemes/RelativeDescentAffineEssentialSurjectivity.lean` (the
globalization of the essential-surjectivity half of Stacks 0DI8 off its affine case), of
`StacksFrontier/Topology/Sheaves/Cohomology/DerivedCategory/GlueingOverAFiniteCover.lean` (the
two-open case of Stacks 0D6A, where `DCAG.Cohomology.GlueingComplexes.exists_glueing` is stated
for derived pullback and Situation 0D67 for restriction functors), and of
`library/Preliminaries/CohomologyOfSheaves/DerivedPullback/OpenImmersionRestriction.lean` itself.

## References

* [Stacks Project, Lemma 20.28.6 (Tag 079W)](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Lemma 20.28.9 (Tag 0D5S)](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Lemma 20.33.4 (Tag 08BW)](https://stacks.math.columbia.edu/tag/08BW)
* [Stacks Project, Lemma 20.47.1 (Tag 08DG)](https://stacks.math.columbia.edu/tag/08DG)
* [Stacks Project, Lemma 20.47.2 (Tag 08DR)](https://stacks.math.columbia.edu/tag/08DR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction ExtensionByZeroModules
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace DCAG.Homology

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasDerivedCategory.{w₃} C]

/-! ### The universal property of the two comparisons -/

/-- **The functor an exact functor induces on derived categories is a left derived functor.**
Its structure map `CategoryTheory.Functor.mapDerivedCategoryFactorsh` is invertible, so it
inverts the quasi-isomorphisms. -/
instance isLeftDerivedFunctor_mapDerivedCategoryFactorsh (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    F.mapDerivedCategory.IsLeftDerivedFunctor F.mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) :=
  Functor.isLeftDerivedFunctor_of_inverts _ _ F.mapDerivedCategoryFactorsh

/-! ### Change of functor -/

/-- **An isomorphism of exact functors induces an isomorphism of the functors they induce on
derived categories.**  The instance binders are named because the intended application crosses
two definitionally equal spellings of a category of modules, for which instance search does not
find the additivity witness; see the implementation notes. -/
def mapDerivedCategoryIsoOfIso (F G : A ⥤ B) [instFa : F.Additive] [instGa : G.Additive]
    [instFl : PreservesFiniteLimits F] [instFc : PreservesFiniteColimits F]
    [instGl : PreservesFiniteLimits G] [instGc : PreservesFiniteColimits G] (e : F ≅ G) :
    F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  leftDerivedIsoMapDerivedCategoryOfIso F G F.mapDerivedCategory
    F.mapDerivedCategoryFactorsh.hom e

end DCAG.Homology

end
