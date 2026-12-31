/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAssociatedModuleExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.RepresentedHigherDirectImageComparison
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardInduction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformLocalGenerators
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformUniversalProperty
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GlobalFunctionsColimit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartsHaveEnoughObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleOfIsIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedTriangulated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SmallEtaleBaseChangeMate
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.ChowLemmaAffineBase
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasicoherentDerivedCategory
public import Preliminaries.Categories.Adjunction.ConjugateNaturality
public import Preliminaries.Categories.Adjunction.MatesChangeOfCategories
public import Preliminaries.Categories.Adjunction.RestrictMates
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleRightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.DerivedCategories.LocalizationLeftKanExtension
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Preliminaries.DerivedCategories.ProjectiveHomologyCoproduct
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import Preliminaries.MoreOnAlgebra.Duality.KoszulOrthogonality.AffineDetection
public import Preliminaries.MoreOnAlgebra.Truncation.DerivedKoszulObject
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.Stacks.Sites.Descent.OfRefinement
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.ModuleDirectSums
public import SchemeTheory.CohomologyOfSchemes.QcohShortExact.MayerVietorisInjective
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.EtaleCohomology.IntegralPushforwardBoundedSite
public import SchemeTheory.EtaleCohomology.IntegralPushforwardExact
public import SchemeTheory.EtaleCohomology.SmallEtaleAbelianDerivedFunctors
public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.Descend
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.EtaleLocalStructure
public import SchemeTheory.TopologiesOnSchemes.Etale.BoundedCovering
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms

/-!
# The unit of the associated-module adjunction at a quasi-coherent module

Let `U` be an object of the big fppf site over `S`, with underlying scheme `T`, and let
`h_U = yoneda.obj U` be the algebraic space it represents. The associated-module functor
`(-)^a : Mod(𝒪_T) ⥤ Mod(𝒪_{h_U})` of Stacks 03DU (4) is left adjoint to the direct image `ε_*` to
the Zariski site, and the unit is an isomorphism at quasi-coherent modules.

## Main results

* `AlgebraicGeometry.Space.isIso_representedAssociatedModuleZariskiAdjunction_unit_app`: the unit of
  `(-)^a ⊣ ε_*` is an isomorphism at a quasi-coherent module.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

attribute [local instance 5000] SheafOfModules.instAbelian

universe w w' u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The unit of `(-)^a ⊣ ε_*` is an isomorphism at a quasi-coherent module (Stacks 0GN7): it is the
unit of the associated-module adjunction of the small étale site of the scheme, followed by the
image of the unit of an equivalence. -/
theorem isIso_representedAssociatedModuleZariskiAdjunction_unit_app
    (F : ((BigFppfOver.toScheme B S hS).obj U).Modules) (hF : F.IsQuasicoherent) :
    IsIso ((representedAssociatedModuleZariskiAdjunction B S hS U).unit.app F) := by
  have := _root_.AlgebraicGeometry.SmallEtale.unitIsoOnQuasicoherent (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⟨F, hF⟩
  rw [show representedAssociatedModuleZariskiAdjunction B S hS U =
      (_root_.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).comp
        (representedModuleEquivalence.{u, u} B S hS U).toAdjunction from rfl,
    Adjunction.comp_unit_app]
  have : IsIso ((representedModuleEquivalence.{u, u} B S hS U).toAdjunction.unit.app
      ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj F)) := by
    rw [Equivalence.toAdjunction_unit]
    infer_instance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (Functor.map_isIso _ _)

end AlgebraicGeometry.Space
