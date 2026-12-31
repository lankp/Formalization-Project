/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralClosedImageGenericLength.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.SeparatedQuasiFiniteEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuasiCompactDiagonalQuasiAffine
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GenericRationalFunctions
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralDominantMorphism
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralGenericallyFinite
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.GenericPoint
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.GeometricStalkExactness
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.IntegralClosedImage
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.TranscendenceDegreeBound
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.ClosedImmersionStalk
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartCohomologyVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismHigherDirectImageVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageHigherRank
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubmoduleColimitNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DecentOpenSubspace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DominantGenericPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartGeneralizations
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FiniteOverDenseOpenSubspace
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.TopologyTransfer
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ClosedSubspaceStructureSheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FiniteProperQuasiFinite
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FlatLocusGeometricPoint
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforwardExactness
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeEtaleLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartsHaveEnoughObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Presentation.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.CohomologyOfSheaves.CompactSubset.CompactSections
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import Preliminaries.CommutativeAlgebra.Localization.LocalizedModuleTwoStep
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.RlimBasic
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.Schemes.IdealSheafComapMul
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The image of an integral closed subspace

Let `f : Y ⟶ X` be a morphism of algebraic spaces over `S` with `X` decent, and `Z ⊆ Y` an integral
closed subspace.  Its image `f(Z)` is the integral closed subspace of `X` on the closure of
`f(|Z|)`.

## Main definitions

* `AlgebraicGeometry.Space.IntegralClosedSubspace.toClosureImage`: the morphism `Z ⟶ f(Z)`

## Main results

* `AlgebraicGeometry.Space.IntegralClosedSubspace.closureImage_subspace_eq_schemeTheoreticImage`:
  `f(Z)` is the scheme-theoretic image of `Z ⟶ X`
* `AlgebraicGeometry.Space.IntegralClosedSubspace.dimension_eq_dimension_closureImage_add`: the
  dimension of `Z` in terms of that of `f(Z)`

## References

* [Stacks Project, Tag 0830](https://stacks.math.columbia.edu/tag/0830)
* [Stacks Project, Tag 0EDC](https://stacks.math.columbia.edu/tag/0EDC)
* [Stacks Project, Tag 0EDJ](https://stacks.math.columbia.edu/tag/0EDJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The image as a scheme-theoretic image -/

/-- The image `f(Z)` is the scheme-theoretic image of `Z ⟶ X`. -/
theorem IntegralClosedSubspace.closureImage_subspace_eq_schemeTheoreticImage
    (hX : IsAlgebraicSpace B S hS X) (hXdec : IsDecentSpace B S hS X) (f : Y ⟶ X)
    (Z : IntegralClosedSubspace B S hS Y) :
    (IntegralClosedSubspace.closureImage B S hS hX hXdec f Z).subspace =
      schemeTheoreticImageSubfunctor B S hS (Z.subspace.ι ≫ f) :=
  (schemeTheoreticImageSubfunctor_eq_of_isReduced_of_range_pointsMap_eq B S hS _
    Z.isClosedSubspace.1 hX Z.isIntegralSpace.1
    (IntegralClosedSubspace.closureImage B S hS hX hXdec f Z).isClosedSubspace
    (IntegralClosedSubspace.closureImage B S hS hX hXdec f Z).isIntegralSpace.1
    (by
      rw [IntegralClosedSubspace.range_pointsMap_ι_comp B S hS f Z]
      exact IntegralClosedSubspace.subspacePointSet_closureImage B S hS hX hXdec f Z)).symm

/-- The morphism `Z ⟶ f(Z)` from an integral closed subspace to its image. -/
@[ega "IV 6.11.9" "partial"]
noncomputable def IntegralClosedSubspace.toClosureImage (hX : IsAlgebraicSpace B S hS X)
    (hXdec : IsDecentSpace B S hS X) (f : Y ⟶ X) (Z : IntegralClosedSubspace B S hS Y) :
    Z.subspace.toFunctor ⟶
      (IntegralClosedSubspace.closureImage B S hS hX hXdec f Z).subspace.toFunctor :=
  Subfunctor.lift (Z.subspace.ι ≫ f) (by
    rw [IntegralClosedSubspace.closureImage_subspace_eq_schemeTheoreticImage B S hS hX hXdec f Z]
    exact range_le_schemeTheoreticImageSubfunctor B S hS _)

/-- The composite of `Z ⟶ f(Z)` and the inclusion `f(Z) ⟶ X` is `Z ⟶ Y ⟶ X`. -/
@[reassoc (attr := simp)]
theorem IntegralClosedSubspace.toClosureImage_ι (hX : IsAlgebraicSpace B S hS X)
    (hXdec : IsDecentSpace B S hS X) (f : Y ⟶ X) (Z : IntegralClosedSubspace B S hS Y) :
    IntegralClosedSubspace.toClosureImage B S hS hX hXdec f Z ≫
        (IntegralClosedSubspace.closureImage B S hS hX hXdec f Z).subspace.ι =
      Z.subspace.ι ≫ f :=
  Subfunctor.lift_ι _ _

/-- The morphism `Z ⟶ f(Z)` is dominant. -/
theorem IntegralClosedSubspace.isDominant_toClosureImage (hX : IsAlgebraicSpace B S hS X)
    (hXdec : IsDecentSpace B S hS X) (f : Y ⟶ X) (Z : IntegralClosedSubspace B S hS Y) :
    IsDominant B S hS (IntegralClosedSubspace.toClosureImage B S hS hX hXdec f Z) :=
  IntegralClosedSubspace.isDominant_of_comp_ι_eq_closureImage B S hS hX hXdec f Z _
    (IntegralClosedSubspace.toClosureImage_ι B S hS hX hXdec f Z)

/-- If `f` is proper, then so is `Z ⟶ f(Z)`. -/
theorem IntegralClosedSubspace.isProper_toClosureImage (hY : IsAlgebraicSpace B S hS Y)
    (hX : IsAlgebraicSpace B S hS X) (hXdec : IsDecentSpace B S hS X) (f : Y ⟶ X)
    (hf : IsProper B S hS f) (Z : IntegralClosedSubspace B S hS Y) :
    IsProper B S hS (IntegralClosedSubspace.toClosureImage B S hS hX hXdec f Z) :=
  IntegralClosedSubspace.isProper_of_comp_ι_eq B S hS hY hX f hf Z _ _
    (IntegralClosedSubspace.toClosureImage_ι B S hS hX hXdec f Z)

/-- The morphism `Z ⟶ f(Z)` takes the generic point to the generic point. -/
theorem IntegralClosedSubspace.isGenericPoint_pointsMap_toClosureImage
    (hX : IsAlgebraicSpace B S hS X)
    (hXdec : IsDecentSpace B S hS X) (f : Y ⟶ X) (Z : IntegralClosedSubspace B S hS Y) :
    IsGenericPoint
      (pointsMap B S hS Z.subspace.toFunctor
        (IntegralClosedSubspace.toClosureImage B S hS hX hXdec f Z)
        (Z.genericPoint B S hS))
      (Set.univ : Set (points B S hS
        (IntegralClosedSubspace.closureImage B S hS hX hXdec f Z).subspace.toFunctor)) :=
  isGenericPoint_pointsMap_of_isDominant B S hS _
    (IntegralClosedSubspace.isDominant_toClosureImage B S hS hX hXdec f Z)
    (Z.closure_singleton_genericPoint B S hS)

/-! ### Dimension and degree -/

/-- Let `f : Y ⟶ X` be proper and `X` decent and locally Noetherian.  The dimension of an integral
closed subspace `Z ⊆ Y` is that of `f(Z)` plus the transcendence degree of the generic point of `Z`
over that of `f(Z)`. -/
theorem IntegralClosedSubspace.dimension_eq_dimension_closureImage_add
    (hY : IsAlgebraicSpace B S hS Y) (hX : IsAlgebraicSpace B S hS X)
    (hXdec : IsDecentSpace B S hS X)
    (hXLN : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (f : Y ⟶ X) (hf : IsProper B S hS f) (Z : IntegralClosedSubspace B S hS Y) :
    dimension B S hS Z.subspace.toFunctor Z.isClosedSubspace.1 =
      dimension B S hS
          (IntegralClosedSubspace.closureImage B S hS hX hXdec f Z).subspace.toFunctor
          (IntegralClosedSubspace.closureImage B S hS hX hXdec f Z).isClosedSubspace.1 +
        (residueFieldTranscendenceDegreeAt B S hS
          (IntegralClosedSubspace.toClosureImage B S hS hX hXdec f Z) (Z.genericPoint B S hS) :
            WithBot ℕ∞) :=
  let W := IntegralClosedSubspace.closureImage B S hS hX hXdec f Z
  dimension_eq_dimension_add_transcendenceDegree B S hS Z.isClosedSubspace.1 W.isClosedSubspace.1
    (hasEtaleLocalProperty_isLocallyNoetherian_closedSubfunctor B S hS ⟨X, hX⟩ hXLN
      W.isClosedSubspace) Z.isIntegralSpace.isDecentSpace W.isIntegralSpace.isDecentSpace
    (IntegralClosedSubspace.isDominant_toClosureImage B S hS hX hXdec f Z)
    (IntegralClosedSubspace.isProper_toClosureImage B S hS hY hX hXdec f hf Z)
    (Z.closure_singleton_genericPoint B S hS) _
    ((residueFieldTranscendenceDegreeAt_eq_iff B S hS _ Z.isClosedSubspace.1
      W.isClosedSubspace.1 _ _).1 rfl)

end AlgebraicGeometry.Space
