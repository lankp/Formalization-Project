/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModificationExcisionFull.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.SeparatedQuasiFiniteEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Extension
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ZariskiCoverGlue
public import AlgebraicSpaceTheory.AlgebraizationOfFormalSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentabilityCriteria
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.PreimagePointSet
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DecentOpenSubspace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceExistence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalMorphism.IsBirational
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.Fppf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.TopologyTransfer
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FinitePresentationFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FlatFpqcLocality
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FppfSourceLocalityFiniteType
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcMorphismDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiFiniteFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SeparatedFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupDominating
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupExtension
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupSeparation
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAffineChartRees
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.GroupoidTwist
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleSplitting
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ImageOnPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Normal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NormalizationAtlasChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedSubset
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedMonoCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.BirationalMorphism.OpenCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Chow.IntegralClosedSubspaceMaps
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleSchematicLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import Preliminaries.Categories.SubfunctorFactor
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Etale.LocalStructure
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import Preliminaries.Topology.Dimension.MaximalPointDrop
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Stability
public import SchemeTheory.MorphismsOfSchemes.Normalization.GenericPointResidueSpectrum
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical

/-!
# Sections of a morphism that is an isomorphism over a subfunctor

A morphism of presheaves that restricts to an isomorphism over a subfunctor of the target is
injective on the sections with image in this subfunctor.

## Main results

* `AlgebraicGeometry.Space.eq_of_app_eq_of_mem`: let `g` be a morphism which restricts to an
  isomorphism from the preimage of a subfunctor onto that subfunctor. Two sections with the same
  image are equal if that image lies in the subfunctor.

## References

* [Stacks Project, Tag 0BGY](https://stacks.math.columbia.edu/tag/0BGY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Separation over a subfunctor -/

/-- Let `g` be a morphism which restricts to an isomorphism from the preimage of a subfunctor onto
that subfunctor. Two sections with the same image are equal if that image lies in the subfunctor. -/
theorem eq_of_app_eq_of_mem {F W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : F ⟶ W)
    (W₀ : Subfunctor W) (hiso : IsIso (W₀.fromPreimage g)) {A : (BigFppfOver B S hS)ᵒᵖ}
    {x₁ x₂ : F.obj A} (hx : g.app A x₁ = g.app A x₂) (h₁ : g.app A x₁ ∈ W₀.obj A) :
    x₁ = x₂ := by
  have h₂ : g.app A x₂ ∈ W₀.obj A := hx ▸ h₁
  have key : ∀ a : (W₀.preimage g).toFunctor.obj A,
      (inv (W₀.fromPreimage g)).app A ((W₀.fromPreimage g).app A a) = a := by
    intro a
    have hid := ConcreteCategory.congr_hom
      (NatTrans.congr_app (IsIso.hom_inv_id (W₀.fromPreimage g)) A) a
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, types_comp_apply,
      NatTrans.id_app, types_id_apply] using hid
  have heq : (W₀.fromPreimage g).app A ⟨x₁, h₁⟩ = (W₀.fromPreimage g).app A ⟨x₂, h₂⟩ :=
    Subtype.ext hx
  have hsub : (⟨x₁, h₁⟩ : (W₀.preimage g).toFunctor.obj A) = ⟨x₂, h₂⟩ :=
    (key ⟨x₁, h₁⟩).symm.trans
      ((congrArg ((inv (W₀.fromPreimage g)).app A) heq).trans (key ⟨x₂, h₂⟩))
  exact congrArg Subtype.val hsub

end AlgebraicGeometry.Space

end
