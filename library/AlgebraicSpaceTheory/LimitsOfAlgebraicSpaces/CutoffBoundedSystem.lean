/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/CutoffBoundedSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineLimitExistence
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import Mathlib.CategoryTheory.Filtered.Final
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ElementaryChartWSystem
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartRespectsIso
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FinitePresentationSliceGlueing.SubterminalRestriction
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoproductQuasiCompact
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteTypeStackSmall
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeLocalCriteria
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactZariskiLocalTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoproductClopenSubspaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ZariskiCover
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import Mathlib.CategoryTheory.Comma.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableOpenSubspace
public import SchemeTheory.TopologiesOnSchemes.BigFppfOverTypeSheafification
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationSliceGlueing.FppfMayerVietoris
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.GluedQuotientFiniteTypeOverIntegers
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeLimitApproximation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.Perfect.Limits
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants

/-!
# Inverse systems bounded by the cutoff, with no condition on the cofinality

The descent results of the chapter on limits of algebraic spaces form, from an inverse system
`D` of algebraic spaces with affine transition morphisms, the limits of the affine charts of
its stages cut out by an affine test object; they hold when those limits lie in the big fppf
site. In this library their first forms ask for that through the index: fewer stages than the
cofinality of the site's cutoff. That bound cannot be met by the output of Stacks 07SU: for a
field `F` with `#F` equal to that cofinality, no inverse system of schemes of finite
presentation over `ℤ` with fewer stages has limit `Spec F`.

`AlgebraicGeometry.Space.IsCutoffBoundedSystem` asks instead for fewer stages than the cutoff
itself, a bound on the hom types, and `AlgebraicGeometry.Space.BaseChangeSizeBounded`: one
cardinal below the cutoff bounding all the base changes of the stages over a stage along a test
morphism. That is the hypothesis of the library's cofinality-free chart limit
`AlgebraicGeometry.Space.AffineChartSystem.limitBridgeOfBaseChangeSizeBounded`; it holds for a
system of algebraic spaces of finite type over `ℤ` indexed by fewer than `B.cutoff` stages.

## Main results

Nothing here is registered.

## References

* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 0CP9](https://stacks.math.columbia.edu/tag/0CP9)
* [Stacks Project, Tag 0A0X](https://stacks.math.columbia.edu/tag/0A0X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **An inverse system bounded by the cutoff.** Fewer stages than the cutoff of the site, one
cardinal below the cutoff bounding the hom types, and uniformly bounded base changes of the
stages (`AlgebraicGeometry.Space.BaseChangeSizeBounded`). No condition on the cofinality of the
cutoff is involved. -/
def IsCutoffBoundedSystem {J : Type u} [Category.{u} J]
    (D : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  #J < B.cutoff ∧ (∃ ν : Cardinal.{u}, ν < B.cutoff ∧ ∀ i j : J, #(i ⟶ j) ≤ ν) ∧
    BaseChangeSizeBounded B S hS D

/-- An inverse system indexed by the opposite of a preorder with fewer elements than the cutoff
and with uniformly bounded base changes is bounded by the cutoff: its hom types have at most
one element. -/
theorem isCutoffBoundedSystem_of_preorder {I : Type u} [Preorder I]
    {D : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hI : #I < B.cutoff)
    (hB : BaseChangeSizeBounded B S hS D) : IsCutoffBoundedSystem B S hS D :=
  ⟨(Cardinal.mk_congr equivToOpposite.symm).trans_lt hI,
    ⟨1, one_lt_aleph0.trans B.aleph0_lt_cutoff, fun _ _ => le_one_iff_subsingleton.2 inferInstance⟩,
    hB⟩

end AlgebraicGeometry.Space

end
