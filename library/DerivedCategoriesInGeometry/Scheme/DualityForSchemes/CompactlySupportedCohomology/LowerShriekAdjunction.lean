/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactlySupportedCohomology/LowerShriekAdjunction.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedBelowDerivedDirectImage
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CompactlySupportedCohomology.ShriekTrianglesData
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageDuality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.CompositionMonoidal
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekCoherent
public import Preliminaries.Categories.Limits.InverseSystemDifference
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceWeakSerre
public import Preliminaries.CohomologyOnSites.InternalHom.InvertibleDerivedSheafHomCounitOnASite
public import Preliminaries.CohomologyOnSites.InternalHom.PushforwardAlongEquivalence
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.Hypercoverings.Sites.FreeAbelianSheaf
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.SheavesOnSpaces.RingedSpace.PushforwardStructureSheaf
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly

/-!
# The adjointness of `Rf_!` and `f^!`

In Situation [Stacks, Tag 0F42] let `f : X ⟶ Y` be a morphism of `FTS_S`. For `K` in
`D^b_{Coh}(𝒪_X)` and `L` in `D^+_{Coh}(𝒪_Y)`,
`Hom_X(K, f^! L) = Hom_{Pro-D^+_{Coh}(𝒪_Y)}(Rf_! K, L)`, bifunctorially in `K` and `L`
([Stacks, Tag 0G51]).

For a compactification `j : X ⟶ X̄` with structure morphism `f̄ : X̄ ⟶ Y` this is the chain
`Hom(Rf̄_* Rj_! K, L) = Hom(Rj_! K, f̄^! L) = Hom(K, j^* f̄^! L)`.

## References

* [Stacks Project, Tag 0AU1](https://stacks.math.columbia.edu/tag/0AU1)
* [Stacks Project, Tag 0F42](https://stacks.math.columbia.edu/tag/0F42)
* [Stacks Project, Tag 0G4K](https://stacks.math.columbia.edu/tag/0G4K)
* [Stacks Project, Tag 0G51](https://stacks.math.columbia.edu/tag/0G51)
-/

@[expose] public noncomputable section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

attribute [local instance] CategoryTheory.uliftCategory

universe u v

namespace CategoryTheory.Functor

/-- A functor between categories with objects and morphisms in `Type v` has pointwise left Kan
extensions of functors to `Type v`: `Type v` has the colimits over the comma categories
involved. -/
theorem hasPointwiseLeftKanExtension_of_type {C D : Type v} [Category.{v} C] [Category.{v} D]
    (L : C ⥤ D) (A : C ⥤ Type v) : L.HasPointwiseLeftKanExtension A :=
  fun _ ↦ inferInstance

/-- A functor between categories with objects and morphisms in `Type v` has left Kan extensions of
functors to `Type v`. -/
theorem hasLeftKanExtension_of_type {C D : Type v} [Category.{v} C] [Category.{v} D]
    (L : C ⥤ D) (A : C ⥤ Type v) : L.HasLeftKanExtension A :=
  have := hasPointwiseLeftKanExtension_of_type L A
  inferInstance

end CategoryTheory.Functor
