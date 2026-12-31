/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CohomologyPullbackMapResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartOfOpenMorphismLift
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyPullback
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Stacks.InvertibleCoherent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreInducing
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonablePermanence
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ClosedSubsetsOfProperSpaces
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.QuasiFiniteAtComposition
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ModuleMapChartRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.CompositeChartData
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineChartBaseChangePresieve
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationCancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModulePointChartIndependence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackSupportEquality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactAffineMorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae03KM
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SpaceRationalFunctionChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianChartDiagramsOfModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartBaseChangeComparisonBijective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionToOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeIdEtaleChartTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteLocallyFreeChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InjectiveQuasicoherentPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleModuleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelianSmallEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesTensorQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSeparator
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffinePushforwardQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteContainsSpec
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.AffineEtaleEnlargementOfOpen.Enlargement
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
public import Preliminaries.CommutativeAlgebra.TensorProduct.SubmoduleFaithfullyFlatDescent
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorExtendHomology
public import Preliminaries.DerivedCategories.DerivedCategory.PostcomposedTotalRightDerived
public import Preliminaries.DerivedCategories.RightDerivedCoEdgeAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
public import Preliminaries.ModulesOnSites.Sites.Cohomology.DerivedPushforward.PullbackAdjunction
public import Preliminaries.ModulesOnSites.Spaces.FiniteLocallyFreeSiteComparison
public import Preliminaries.MoreOnAlgebra.CompositeCollapseResolution
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCoveringFpqc
public import SchemeTheory.Descent.Modules.FiniteLocallyFreeDescent.Fpqc
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.RelativeWeakAssassin.FinitePushforward
public import SchemeTheory.EtaleMorphismsOfSchemes.ElementaryNeighborhood.ProjectiveSectionsAlongFibre
public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeNeighborhood
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullbackFibre
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.ContainmentConstructible
public import SchemeTheory.PicardSchemesOfCurves.Group
import Preliminaries.DerivedCategories.RightDerivedCoEdge

/-!
# The pullback map on cohomology by injective resolutions

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SiteModules
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Cohomology.RightDerivedCoEdge (homologyToMapHomology)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS}

attribute [local instance 10000] modulesAbelianSmallEtale
attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules

/-- The pullback map `Hⁿ(Y, G) ⟶ Hⁿ(X, f^* G)` is `Hⁿ(Y, -)` of the unit `G ⟶ f_* f^* G`, followed
by `Hⁿ(Y, f_* f^* G) ≅ Hⁿ(X, f^* G)`, written as a composition of three maps. -/
private theorem cohomologyPullbackMap_eq_comp (f : X ⟶ Y)
    (haff : IsAffineHom B S hS f.hom) (hflat : IsFlat B S hS f.hom)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (hG : G.IsQuasicoherentOnSite) (n : ℕ) :
    have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS Y.1 Y.2
    have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS X.1 X.2
    cohomologyPullbackMap B S hS f haff hflat G hG n =
      ((globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).rightDerived n).map
          ((modulePullbackAdjunction B S hS f).unit.app G) ≫
        (DCAG.RightDerivedComp.objIsoOfAcyclicImage (modulePushforward B S hS f)
          (globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
          (fun n hn ↦
            isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite
              B S hS f haff _
              (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS f G hG) n hn)
          (acyclicPushforwardOfInjective B S hS f) n).inv ≫
        (NatTrans.rightDerived (globalSectionsPushforwardIsoSite B S hS f).hom n).app
          ((modulePullback B S hS f).obj G) ≫
        ((globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerivedCompIso
            (globalSectionsRestrictScalars B S hS f) n).hom.app
          ((modulePullback B S hS f).obj G) :=
  rfl

/-- Let `γ` be a morphism from an injective resolution of `G` to the direct image of one of `f^* G`
that extends the unit `G ⟶ f_* f^* G`. The pullback map `Hⁿ(Y, G) ⟶ Hⁿ(X, f^* G)` is induced by `γ`.
-/
theorem isoRightDerivedObj_inv_comp_cohomologyPullbackMap (f : X ⟶ Y)
    (haff : IsAffineHom B S hS f.hom) (hflat : IsFlat B S hS f.hom)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (hG : G.IsQuasicoherentOnSite)
    (γ : (injectiveResolution G).cocomplex ⟶
      ((modulePushforward B S hS f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (injectiveResolution ((modulePullback B S hS f).obj G)).cocomplex)
    (hγ : (injectiveResolution G).ι.f 0 ≫ γ.f 0 =
      (modulePullbackAdjunction B S hS f).unit.app G ≫
        (modulePushforward B S hS f).map
          ((injectiveResolution ((modulePullback B S hS f).obj G)).ι.f 0)) (n : ℕ) :
    ((injectiveResolution G).isoRightDerivedObj (globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)) n).inv ≫
        cohomologyPullbackMap B S hS f haff hflat G hG n =
      (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).map
          (((globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).mapHomologicalComplex
              (ComplexShape.up ℕ)).map γ) ≫
        (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).map
          ((NatTrans.mapHomologicalComplex (globalSectionsPushforwardIsoSite B S hS f).hom
            (ComplexShape.up ℕ)).app
              (injectiveResolution ((modulePullback B S hS f).obj G)).cocomplex) ≫
        (DCAG.DerivedIndexing.mapExactHomologyIso (globalSectionsRestrictScalars B S hS f)
          (((globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).mapHomologicalComplex
              (ComplexShape.up ℕ)).obj
                (injectiveResolution ((modulePullback B S hS f).obj G)).cocomplex) n).hom ≫
        (globalSectionsRestrictScalars B S hS f).map
          ((injectiveResolution ((modulePullback B S hS f).obj G)).isoRightDerivedObj
            (globalSectionsFunctor.{u + 1, u, u, u}
              (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) n).inv := by
  have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS Y.1 Y.2
  have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS X.1 X.2
  have hZ := fun n hn ↦
    isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite B S hS f haff _
      (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS f G hG) n hn
  have hA := DCAG.RightDerivedComp.isoRightDerivedObj_inv_comp_map_comp_objIsoOfAcyclicImage_inv
    (modulePushforward B S hS f) (globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
    hZ (acyclicPushforwardOfInjective B S hS f) (injectiveResolution G)
    ((modulePullbackAdjunction B S hS f).unit.app G) γ hγ n
  have hB := InjectiveResolution.rightDerived_app_eq (globalSectionsPushforwardIsoSite B S hS f).hom
    (injectiveResolution ((modulePullback B S hS f).obj G)) n
  have hC := DCAG.RightDerivedComp.isoRightDerivedObj_inv_comp_rightDerivedCompIso_hom_app
    (globalSectionsFunctor.{u + 1, u, u, u} (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
    (globalSectionsRestrictScalars B S hS f) n ((modulePullback B S hS f).obj G)
  refine (congrArg (((injectiveResolution G).isoRightDerivedObj
    (globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)) n).inv ≫ ·)
    (cohomologyPullbackMap_eq_comp B S hS f haff hflat G hG n)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans hA)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((congrArg (_ ≫ ·) hB).trans (Iso.inv_hom_id_assoc _ _))).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hC)

end AlgebraicGeometry.Space
