/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentDevissageHigherRankIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageFiltration
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageHigherRank
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentFiniteProduct
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentIntersectionPushforward
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealCoproductGenericIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPointsInjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchemeTheoreticSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforwardExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealSupportIrreducible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentIdealMeet
public import Preliminaries.Tags.StacksAttribute

/-!
# The dévissage principle of Stacks 08AN with the coherence clause of 07UH proved

`AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageHigherRank` states the
higher-rank form of
the dévissage principle, [Stacks, Tag 08AN], with three hypotheses beside the source's list: the
conclusion of Stacks 07UR, the coherence clause of Stacks 07UH for the direct image of a
quasi-coherent sheaf of ideals on a closed subspace
(`AlgebraicGeometry.Space.IdealPushforwardCoherent`), and the two inputs of the given-map form of
Stacks 07UQ (`AlgebraicGeometry.Space.ExistsSupportModuleAndGenericTrivialization`). This file
proves the last two, so that only the conclusion of Stacks 07UR stays a hypothesis.

## Main results

* `AlgebraicGeometry.Space.idealPushforwardCoherent`: the coherence clause of Stacks 07UH on a
  locally Noetherian algebraic space.

## References

* [Stacks Project, Tag 08AN](https://stacks.math.columbia.edu/tag/08AN)
* [Stacks Project, Tag 07UH](https://stacks.math.columbia.edu/tag/07UH)
* [Stacks Project, Tag 07UQ](https://stacks.math.columbia.edu/tag/07UQ)
* [Stacks Project, Tag 07UR](https://stacks.math.columbia.edu/tag/07UR)
* [Stacks Project, Tag 07US](https://stacks.math.columbia.edu/tag/07US)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The coherence clause of Stacks 07UH.**  On a locally Noetherian algebraic space the direct
image of a quasi-coherent sheaf of ideals on a closed subspace is coherent, which is
`AlgebraicGeometry.Space.IdealPushforwardCoherent`.

The inclusion of a closed subspace is a closed immersion, and the direct image of a
quasi-coherent sheaf of ideals along a closed immersion into a locally Noetherian algebraic space
is coherent by `AlgebraicGeometry.Space.isCoherent_modulePushforward_quasicoherentIdeal`, which
is the submodule clause of Stacks 07UD applied to the coherent `i_*𝒪_Z`. -/
theorem idealPushforwardCoherent (X : AlgebraicSpaces B S hS)
    (hN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} => IsLocallyNoetherian V)) :
    IdealPushforwardCoherent B S hS X := fun _Z hZ I =>
  isCoherent_modulePushforward_quasicoherentIdeal B S hS hN (closedSubfunctorι B S hS hZ) hZ.2 I

end AlgebraicGeometry.Space

end
