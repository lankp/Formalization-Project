/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ElementaryChartWSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.GluedQuotientFiniteTypeOverIntegers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplementQuasiSeparated
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.FiberPower
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.ActionGroupoid
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.ActionRelationDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.DegreeFiltration
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.Strata
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.ElementaryChartKernelPair
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.NoetherianApproximation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae03KM
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallZariskiSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.OneAffineOpenStep
public import SchemeTheory.LimitsOfSchemes.StepFull
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.Induction
public import SchemeTheory.LimitsOfSchemes.NoetherianApproximation.Comp
public import SchemeTheory.LimitsOfSchemes.NoetherianApproximation.Reduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedChartRestriction
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageVanishingOnCoveringChart
public import SchemeTheory.CohomologyOfSchemes.ProperAmpleCohomology.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTripleUnit
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.VanishingTransfer
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.StructureSheafCoherent
public import SchemeTheory.MorphismsOfSchemes.SectionRatioNoAmple.Pullback
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SelfProdAffine
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.ProperFlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Groupoids.QuasicoherentFromSpaceBaseEquivalence
public import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist
public import Preliminaries.SetTheory.Cutoff

/-!
# The reindexing step of Stacks 07SU, from a system of étale charts over the stages

This file solves the problem posed in the proof of absolute Noetherian approximation,
Stacks 07SU (`AlgebraicGeometry.Space.NoetherianApproximationExtendsOverElementaryChart`),
from one explicit input: the system of étale charts `W_i ⟶ U_i` over the stages of a Noetherian
approximation `U = lim U_i` of the open part, with `W = W_i ×_{U_i} U` and `W = lim W_i`
(`AlgebraicGeometry.Space.ElementaryChart.WSystem`). In the source that system is produced by
Stacks 07SK, 07SL and 07SR; here its existence is the proposition
`AlgebraicGeometry.Space.ElementaryChart.HasWSystems`, taken as an explicit argument.

Given it, the source "applies Stacks 07RN to `W = lim W_i` and the inclusion `W ⊆ V`" and
"replaces `I` by the directed set `J` found in that lemma"; this is done with the cofinal form
`AlgebraicGeometry.Scheme.FiniteTypeApproximation.exists_isCofinal_of_isLimit`, and the output
is assembled into an `AlgebraicGeometry.Space.ElementaryChart.LimitStageSystem`, to which
`AlgebraicGeometry.Space.ElementaryChart.LimitStageSystem.hasNoetherianApproximation_of_finiteType`
applies.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 07RN](https://stacks.math.columbia.edu/tag/07RN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {hZ : B.Contains (⊤_ Scheme.{u})}

local notation "F" => BigFppfOver.toScheme B (⊤_ Scheme) hZ

end AlgebraicGeometry.Space

end
