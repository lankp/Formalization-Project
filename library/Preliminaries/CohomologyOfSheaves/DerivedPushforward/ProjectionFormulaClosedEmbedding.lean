/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaClosedEmbedding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.PushforwardAndRestriction
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.SupportedSectionsCanonicalMaps



/-!
# Invertibility of the projection-formula map along the inclusion of a closed subset

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces.  The projection-formula map of
[Stacks, Tag 0B53] is

`Rf_*E ⊗^𝐋_{𝒪_Y} K ⟶ Rf_*(E ⊗^𝐋_{𝒪_X} Lf^*K)`,

`DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap`, and [Stacks, Tag 0B55] says
it is an isomorphism whenever `f` is a homeomorphism onto a closed subset.

Writing the map through the unit of `Lf^* ⊣ Rf_*` splits it into three factors,

`Rf_*E ⊗^𝐋 K --η--> Rf_*Lf^*(Rf_*E ⊗^𝐋 K) --Rf_*(α)--> Rf_*(Lf^*Rf_*E ⊗^𝐋 Lf^*K)
   --Rf_*(ε ⊗ 1)--> Rf_*(E ⊗^𝐋 Lf^*K)`,

of which the middle one is invertible for *every* morphism of ringed spaces, the comparison `α`
of [Stacks, Tag 079U] being an isomorphism of bifunctors.  So invertibility of the whole map is
equivalent to invertibility of the outer two, and this file carries that reduction out and then
applies it to the inclusion of a closed subset.

## The inclusion of a closed subset

Everything above except the last hypothesis is unconditional.  Concretely, for
`i = closedSubsetInclusion X Z` with `Z` closed:

* the comparison of [Stacks, Tag 079U] is an isomorphism of bifunctors
  (`DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso`), so the middle factor is
  invertible with no hypothesis at all;
* `Ri_*` is fully faithful.  This is *not* a hypothesis: the functor `i_*^D` induced on derived
  categories by the exact functor `i_*` has invertible unit against `R𝓗_Z`, which is
  [Stacks, Tag 0A3B] part (2) in the form
  `DCAG.Cohomology.SupportedComplexes.isIso_unit_derivedPushforwardAdjunction`, hence `i_*^D`
  is fully faithful; and `Ri_*` is isomorphic to it by the comparison of [Stacks, Tag 0E2K],
  `DCAG.ClosedImmersion.mapDerivedCategoryIsoTotalRightDerived`, since `i_*` is exact;
* consequently the counit `Li^*Ri_*E ⟶ E` is invertible, so the third factor is invertible;
* the unit at `Ri_*E ⊗^𝐋 K` is invertible as soon as that object lies in the essential image of
  `Ri_*`, and by [Stacks, Tag 0AEF] part (2),
  `DCAG.Cohomology.SupportedComplexes.essImage_derivedPushforward_of_supported`, a complex
  whose cohomology sheaves are supported on `Z` does lie there.

The one hypothesis is the *support* statement: that the derived tensor product of a complex
pushed forward from `Z` with an arbitrary complex on `X` again has cohomology supported on `Z`.
It is a statement about the derived tensor product and not a step of the argument here, and it
is the explicit hypothesis `hsupp` of `isIso_projectionFormulaMap_closedSubsetInclusion`.  Its
underived counterpart holds: `DCAG.AffineProjectionFormula.smul_tensorSheaf_eq_zero` makes the
kernel ideal annihilate `i_*𝒢 ⊗ ℋ`, and
`DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso` ([Stacks, Tag 01CB]) kills its
stalks off `Z`.

## Relation to the underived projection formula

`DCAG.AffineProjectionFormula.isIso_projectionFormulaMap` proves the *underived* projection
formula `f_*𝒢 ⊗ ℋ ≅ f_*(𝒢 ⊗ f^*ℋ)` for a `ClosedQuotientMorphismOfRingedSpaces`, i.e. a
homeomorphism onto a closed subset whose comorphism of structure sheaves is in addition locally
surjective.  That extra condition is a genuine strengthening of the hypothesis of
[Stacks, Tag 0B55] — for a homeomorphism of spaces with an arbitrary injection of structure
sheaves the three-factor argument used there breaks down, because `f_*` is then not fully
faithful — so the result does not generalise to a bare closed embedding by that route.

It is, however, *not* a restriction for the inclusion of a closed subset.  The comorphism
`𝒪_X ⟶ i_*(i^{-1}𝒪_X)` of that inclusion *is* locally surjective — this is
`DCAG.SheafOfModules.SupportedSections.isLocallySurjective_inverseImageProjection_c`, the
input of `DCAG.SheafOfModules.SupportedSections.fullyFaithfulModulePushforwardClosedSubset` —
so `closedSubsetInclusion X Z` satisfies the closed-quotient hypothesis and the underived
projection formula applies to it with no extra assumption.  Full faithfulness of `i_*` is what
`fullyFaithfulMapDerivedCategoryClosedSubsetInclusion` below rests on, through
[Stacks, Tag 0A3B].

## References

* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 0B55](https://stacks.math.columbia.edu/tag/0B55)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 0A3B](https://stacks.math.columbia.edu/tag/0A3B)
* [Stacks Project, Tag 0AEF](https://stacks.math.columbia.edu/tag/0AEF)
* [Stacks Project, Tag 0E2K](https://stacks.math.columbia.edu/tag/0E2K)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open scoped CategoryTheory.Prod

universe u

/-! ### The derived projection-formula map on a ringed space -/

namespace DCAG.Cohomology.DerivedProjectionFormula

open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

attribute [local instance] HasDerivedCategory.standard

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Every component of the derived pullback-tensor comparison of [Stacks, Tag 079U] is an
isomorphism: the comparison is the forward map of the isomorphism of bifunctors
`DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso`. -/
instance isIso_pullbackTensorComparison_app
    (p : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) ×
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    IsIso ((pullbackTensorComparison f).app p) :=
  ((DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso f).app p).isIso_hom

end DCAG.Cohomology.DerivedProjectionFormula

end
