/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportFlatBaseChangeIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackInvertibility
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Preliminaries.CohomologyOfSheaves.BaseChange.TorIndependence.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.Perfect.DerivedStalk.ClosedImmersionPushforward
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsComp
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.KFlatResolvingDatum
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.ClosedQuotient
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.DerivedQCoh.Basic
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedComposition
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplexQuasiIso
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaDerived
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import SchemeTheory.MoreOnMorphisms.Morphisms.PseudoCoherent
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMate
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeIndependence.ComparisonEquations
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCharacterization
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.DerivedCategories.DerivedCategory.ExactDerivedHomologyComposition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionAssembly
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.UnitComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportQuasicoherent
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackPerfectAndPseudoCoherent

/-!
# Stacks 0E2M: flat base change for sheaf Hom with exact support

Consider a cartesian diagram of schemes

```
Z' --i'--> X'
|g         |f
Z --i----> X
```

in which `i` is a closed immersion. When `Z` and `X'` are Tor independent over `X`, the section
of the source opened by [Stacks, Tag 0E2J] attaches to it the canonical map

`Lg^* R ℰom(𝒪_Z, K) ⟶ R ℰom(𝒪_{Z'}, Lf^*K)`

of [Stacks, Tag 0E2K], `DCAG.Duality.ExactSupportBaseChange.baseChangeSheafHomExactSupportMap`.
[Stacks, Tag 0E2M] says that it is an isomorphism when `f` is flat, `i` is pseudo-coherent and
`K ∈ D⁺_QCoh(𝒪_X)`; this file proves it.

## The proof

By [Stacks, Tag 0E2L]
(`isIso_baseChangeSheafHomExactSupportMap_app_iff_isIso_derivedPullbackSheafHomMap`, in the
namespace `DCAG.Duality.ExactSupportBaseChange`) the map is an isomorphism exactly when the base
change map

`Lf^* R𝓗om(Ri_*𝒪_Z, K) ⟶ R𝓗om(Lf^*Ri_*𝒪_Z, Lf^*K)`

of Cohomology, Remark [Stacks, Tag 08I3] is. The latter is an isomorphism by [Stacks, Tag 0GM7] (2)
(`isIso_derivedPullbackSheafHomMap_of_isPseudoCoherent`, in the namespace
`DCAG.Cohomology.DerivedInternalHomPullback`): `f` is flat, `Ri_*𝒪_Z` is pseudo-coherent because
`i` is ([Stacks, Tag 0AVX], in the form
`AlgebraicGeometry.Scheme.isPseudoCoherent_pushforward_derivedStructureSheaf`), and `K` is bounded
below, hence locally bounded below. This is the source's first proof with the affine computation of
More on Algebra, Lemma 0ATK replaced by its sheaf-level form, [Stacks, Tag 0GM7], which is proved
by exactly that local computation.

## Hypotheses

The statement is at exactly the source's hypotheses. Tor independence of `Z` and `X'` over `X`,
which the situation of [Stacks, Tag 0E2J] needs for the map to exist, is not assumed: it follows
from the flatness of `f` (`AlgebraicGeometry.torIndependent_of_flat_right`). `K ∈ D⁺_QCoh(𝒪_X)` is
spelled, as elsewhere in this development, as the conjunction of boundedness below
(`DerivedCategoryB.IsBoundedBelow`) and quasi-coherence of the cohomology sheaves
(`DCAG.DerivedQCoh.IsDQCoh`). The proof uses only the first; the source records the same fact in
the footnote to its second proof ("it suffices to assume `K` is in `D⁺(𝒪_X)`"), and
`isIso_baseChangeSheafHomExactSupportMap_app_of_flat_of_isBoundedBelow` states that form.

## Main results

* `AlgebraicGeometry.RingedSpace.isLocallyBoundedBelow_of_isBoundedBelow`: a bounded below object
  is locally bounded below.
* `isIso_baseChangeSheafHomExactSupportMap_app_of_flat_of_isBoundedBelow`, in the namespace
  `DCAG.Duality.ExactSupportBaseChange`: the map of [Stacks, Tag 0E2K] is an isomorphism for
  `K ∈ D⁺(𝒪_X)`.
* `baseChangeSheafHomExactSupportMap_isIso_of_flat_pseudoCoherent`, in the namespace
  `DCAG.Duality.ExactSupportBaseChange`: **[Stacks, Tag 0E2M].**

## References

* [Stacks Project, Tag 0E2M](https://stacks.math.columbia.edu/tag/0E2M)
* [Stacks Project, Tag 0E2K](https://stacks.math.columbia.edu/tag/0E2K)
* [Stacks Project, Tag 0E2L](https://stacks.math.columbia.edu/tag/0E2L)
* [Stacks Project, Tag 0GM7](https://stacks.math.columbia.edu/tag/0GM7)
* [Stacks Project, Tag 08I3](https://stacks.math.columbia.edu/tag/08I3)
* [Stacks Project, Tag 0AVX](https://stacks.math.columbia.edu/tag/0AVX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSpace

/-- A bounded below object of `D(𝒪_X)` is locally bounded below: take the whole space as the
neighbourhood of every point. -/
theorem isLocallyBoundedBelow_of_isBoundedBelow {X : RingedSpace.{u, u}}
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u, u} X))
    (hE : DerivedCategoryB.IsBoundedBelow E) : IsLocallyBoundedBelow X E := by
  obtain ⟨n₀, hn₀⟩ := hE
  exact fun _ => ⟨⊤, trivial, n₀, fun i hi => (restrictModules X ⊤).map_isZero (hn₀ i hi)⟩

end AlgebraicGeometry.RingedSpace

open AlgebraicGeometry
open DCAG.Cohomology.DerivedInternalHomPullback

end
