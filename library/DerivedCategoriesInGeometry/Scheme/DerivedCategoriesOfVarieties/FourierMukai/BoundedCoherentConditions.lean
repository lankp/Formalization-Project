/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/BoundedCoherentConditions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.BoundedCoherent
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorComparison
public import Preliminaries.ModulesOnSites.FlatMorphisms.PullbackPreservesFlatness
public import Preliminaries.CohomologyOnSites.DerivedPullback.KFlatPullbackCyclesInput
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.DerivedPullback.KFlatPullbackAlongRingedTopoi
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.SitesAndSheaves.MorphismOfSites
public import Preliminaries.CohomologyOnSites.DerivedPullback.FactorizationThroughAnAuxiliaryTopos
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsExactness
public import Preliminaries.ModulesOnSites.Sheaf.FlatChangeOfRings
public import Preliminaries.CohomologyOnSites.DerivedPullback.MixedDerivedTensor.SheafificationAndRestrictionOfScalars
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSided
public import SchemeTheory.Schemes.TopoiBridge.Basic
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.DerivedScalarRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.RelativeCupProductCommutativity
public import Preliminaries.CohomologyOnSites.CohomologicalDescent.BoundedBelowDescent
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.BoundedBelowOnARingedSpace
public import Preliminaries.CohomologyOnSites.TorAmplitude.BoundedBelowTensor
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkDerivedTensorTransport
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.SheavesOfModules.StalkExactness
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Intersection.TorFormula.CoherentTorSheaves
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.LocalTorAmplitude
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RegularBoundedCoherentPerfect
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.FlatDegreewise
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOfModules.Flat.Stalk
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.StalkMap
public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative

/-!
# The four conditions under which a Fourier-Mukai functor preserves `D^b_Coh`

Let `S` be a Noetherian scheme, let `X` and `Y` be of finite type over `S` and let
`K ∈ D^b_Coh(𝒪_{X ×_S Y})`. [Stacks, Tag 0FYU] asserts that the Fourier-Mukai functor
`Φ_K(M) = R pr_{2,*}(L pr_1^* M ⊗^𝐋 K)` carries `D^b_Coh(𝒪_X)` into `D^b_Coh(𝒪_Y)` as soon as
one of the following holds:

1. the support of every `H^i(K)` is proper over `Y`, and `K` has finite Tor dimension as an
   object of `D(pr_1^{-1}𝒪_X)`;
2. `K` is represented by a bounded complex of coherent modules, flat over `X`, with support
   proper over `Y`;
3. the support of every `H^i(K)` is proper over `Y`, and `X` is regular;
4. `K` is perfect, the support of every `H^i(K)` is proper over `Y`, and `Y ⟶ S` is flat;

and that in each case the support requirement is automatic when `X ⟶ S` is proper. This file
proves the whole statement.

## Implementation notes

*The common part.* The source shows in all four cases that `T = L pr_1^* M ⊗^𝐋 K` has coherent
cohomology sheaves, is bounded above, has cohomology supported in a closed subset proper over
`Y`, and is bounded below, and then applies [Stacks, Tag 08E2] to `pr₂`. Coherence and the bound
above are `AlgebraicGeometry.derivedCategoryBBounded_fourierMukai_of_isProperOver_supp`, which
asks for the remaining two facts and for [Stacks, Tag 02O5] in the affine-base form; the latter
is the theorem
`AlgebraicGeometry.ProperCoherenceWitness.higherDirectImageIsCoherentOverAffineBase`. The support
of `H^i(T)` is contained in the union of the supports of the finitely many nonzero `H^j(K)`,
because at a point outside that union the stalk of `K` vanishes in the derived category and the
derived tensor product commutes with stalks (`notMem_supp_homology_derivedTensor`); a finite
union of closed subsets proper over `Y` is proper over `Y` by [Stacks, Tag 0CYR].

*Case (1).* Finite Tor dimension over `pr_1^{-1}𝒪_X` is
`DCAG.Cohomology.TorAmplitude.HasFiniteTorDimension` ([Stacks, Tag 08CG]) on the
inverse-image ringed space `(X ×_S Y, pr_1^{-1}𝒪_X)`, read at
`AlgebraicGeometry.Scheme.Hom.derivedScalarRestriction` — the same spelling as relative
perfectness, [Stacks, Tag 0DI0]. Following the source, the bound uses [Stacks, Tag 08DE]
(`DCAG.Cohomology.MixedDerivedTensorOnARingedSpace.derivedMixedTensorIso`): after restriction
of scalars, `K ⊗^𝐋 L pr_1^* M ≅ K ⊗^𝐋_{pr_1^{-1}𝒪_X} pr_1^{-1} M`, and the inverse image
`pr_1^{-1}` is exact. The inverse-image ringed space and the restriction of scalars of
[Stacks, Tag 08DE] are those of [Stacks, Tag 0DI0] on the nose; restriction of scalars commutes
with cohomology and reflects zero objects, so the bound passes back.

*Case (2).* The terms of the complex, read over `pr_1^{-1}𝒪_X`, are flat sheaves of modules
(`AlgebraicGeometry.Scheme.Hom.isFlat_scalarRestriction_of_isFlatOver`), so [Stacks, Tag 08CI]
gives Tor amplitude in the interval where the complex lives; the cohomology sheaves of `K` are
subquotients of the terms, so their supports are proper over `Y`.

*Cases (3) and (4).* Here the bound below is reached without passing through `pr_1^{-1}𝒪_X`,
as the conclusion only needs `T` bounded below. In case (3) every object of `D^b_Coh(𝒪_X)` is
perfect ([Stacks, Tag 0FDC]), hence so is its derived pullback
(`AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback`), which has
finite Tor dimension on the quasi-compact scheme `X ×_S Y`; in case (4) `K` itself is perfect,
and `pr₁` is flat as a base change of `Y ⟶ S`, so `L pr_1^*` is exact and preserves the bound
below of `M`. In both a factor of finite Tor dimension tensored with a bounded-below object is
bounded below. This avoids the source's appeal in case (3) to the finiteness of the Krull
dimension of the rings `A`, which a regular Noetherian ring need not have.

*The final assertion.* When `X ⟶ S` is proper so is `pr₂`, and every closed subset of
`X ×_S Y` is then proper over `Y`; this covers the support requirement in each of the four
forms at once.

## References

* [Stacks Project, Tag 0FYU](https://stacks.math.columbia.edu/tag/0FYU)
* [Stacks Project, Tag 08DE](https://stacks.math.columbia.edu/tag/08DE)
* [Stacks Project, Tag 08E2](https://stacks.math.columbia.edu/tag/08E2)
* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 08CI](https://stacks.math.columbia.edu/tag/08CI)
* [Stacks Project, Tag 0FDC](https://stacks.math.columbia.edu/tag/0FDC)
* [Stacks Project, Tag 0CYR](https://stacks.math.columbia.edu/tag/0CYR)
* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open DCAG.PullbackFactorization
universe u

-- Sheafification on the opens of a space is the instance of the small site here; the instance for
-- enlarged coefficients would make the abelian structures built from it differ by unfolding.
attribute [-instance] DCAG.Cohomology.SpectralLimit.hasSheafifyOpensMax

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

attribute [local instance] DCAG.SheafOfModules.KFlatStalkCriterion.monoidalStalkModuleCat
  DCAG.SheafOfModules.KFlatStalkCriterion.monoidalPreadditiveStalkModuleCat
  DCAG.SheafOfModules.DerivedTensorStalk.stalkKFlatQ_isLocalization
  DCAG.SheafOfModules.DerivedTensorStalk.stalkKFlatQLeft_isLocalization
  SheafOfModules.monoidalCategorySheafTensor

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- The first projection `pr₁ : X ×_S Y ⟶ X` as a morphism of ringed spaces, the form in which
[Stacks, Tag 08DE] and the derived pullback of [Stacks, Tag 06YJ] take it. -/
abbrev fourierMukaiFst : (Limits.pullback f g).toRingedSpace ⟶ X.toRingedSpace :=
  (Limits.pullback.fst f g).toLRSHom.toShHom

end AlgebraicGeometry

end
