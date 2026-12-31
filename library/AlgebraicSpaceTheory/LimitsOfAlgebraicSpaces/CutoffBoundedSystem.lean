/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/CutoffBoundedSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GenericRationalFunctions
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.IntegralClosedImage
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.ProperPullbackSquare
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SelfProdAffine
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSchemeTheoreticSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubmoduleColimitNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageVanishingOnCoveringChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleFlatBaseChangeQuasicoherent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DominantGenericPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreFiniteDecent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FiniteTypeOverIntegers
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GluedEtaleQuotientKernelPair
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GluedEtaleQuotientLimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ModulesOnSpaces
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplementQuasiSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeEtaleLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationArrowIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Perfect.ProperModuleSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Groupoids.PulledBackModuleEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Presentation.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiCohomology
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.ElementaryDistinguishedSquarePushout
public import Preliminaries.Categories.SubfunctorFactor
public import Preliminaries.CommutativeAlgebra.Localization.LocalizedModuleTwoStep
public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTripleUnit
public import SchemeTheory.CohomologyOfSchemes.ProperAmpleCohomology.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.GroupoidSchemes.EquivalenceRelation.ExtensionAlongOpen
public import SchemeTheory.MoreOnMorphisms.Topologies.Etale.FiniteFreeDominationAffine
public import SchemeTheory.MorphismsOfSchemes.ProperComplementExtension
public import SchemeTheory.MorphismsOfSchemes.SectionRatioNoAmple.Pullback
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# Inverse systems bounded by the cutoff of the site

An inverse system of algebraic spaces is *bounded by the cutoff* if it has fewer stages than the
cutoff of the big fppf site and one cardinal below the cutoff bounds all base changes of its stages
over a stage along a test morphism. Then the limits of affine charts of its stages lie in the site.
A system of algebraic spaces of finite type over `ℤ` with fewer stages than the cutoff is bounded by
the cutoff.

## Main definitions

* `AlgebraicGeometry.Space.IsCutoffBoundedSystem`: an inverse system is bounded by the cutoff of the
  site if it has fewer stages than the cutoff, one cardinal below the cutoff bounds its sets of
  morphisms, and one bounds the base changes of its stages (`BaseChangeSizeBounded`).

## Main results

* `AlgebraicGeometry.Space.isCutoffBoundedSystem_of_preorder`: an inverse system indexed by the
  opposite of a preorder is bounded by the cutoff if the preorder has fewer elements than the cutoff
  and the base changes of the stages are uniformly bounded.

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

/-- An inverse system is bounded by the cutoff of the site if it has fewer stages than the cutoff,
one cardinal below the cutoff bounds its sets of morphisms, and one bounds the base changes of its
stages (`BaseChangeSizeBounded`). -/
def IsCutoffBoundedSystem {J : Type u} [Category.{u} J]
    (D : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  #J < B.cutoff ∧ (∃ ν : Cardinal.{u}, ν < B.cutoff ∧ ∀ i j : J, #(i ⟶ j) ≤ ν) ∧
    BaseChangeSizeBounded B S hS D

/-- An inverse system indexed by the opposite of a preorder is bounded by the cutoff if the preorder
has fewer elements than the cutoff and the base changes of the stages are uniformly bounded. -/
theorem isCutoffBoundedSystem_of_preorder {I : Type u} [Preorder I]
    {D : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hI : #I < B.cutoff)
    (hB : BaseChangeSizeBounded B S hS D) : IsCutoffBoundedSystem B S hS D :=
  ⟨(Cardinal.mk_congr equivToOpposite.symm).trans_lt hI,
    ⟨1, one_lt_aleph0.trans B.aleph0_lt_cutoff, fun _ _ ↦ le_one_iff_subsingleton.2 inferInstance⟩,
    hB⟩

end AlgebraicGeometry.Space

end
