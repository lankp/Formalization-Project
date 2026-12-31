/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RepresentedPerfectAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DenseOpenAgreement
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.KernelIdealSheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.KernelIdealSheafIsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RepresentedChartZariskiIdeal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartPushBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartPushSelfChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZeroExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.KernelIdealEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismKernelIdeal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedTriangulated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchemePointsNaturality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcompSlice
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleStructureSheafPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePerfectGenerator
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import Mathlib
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteProjectiveModules
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.Exactness
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingCategory.GlueingDatum
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Modules
public import Preliminaries.DerivedCategories.AdmissibleSubcategories
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.IdealSheafPowers
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonGeneration
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingConstruction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.SetTheory.Basic
public import Preliminaries.SetTheory.Coverings
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleExactAssociatedModule
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.MorphismsOfSchemes.Affine.MorphismRestrictAppTop
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute

/-!
# Perfect complexes on an affine scheme and on its small étale site

## Main results

* `AlgebraicGeometry.Space.isPerfect_representedDerivedAssociatedModule_Q_tilde`: a bounded complex
  of finite projective modules gives a perfect complex on the small étale site of the affine scheme.

## References

* [Stacks Project, Tag 08HG](https://stacks.math.columbia.edu/tag/08HG)
* [Stacks Project, Tag 08EB](https://stacks.math.columbia.edu/tag/08EB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance]
  _root_.AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModule

attribute [local instance 10000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] (hA : B.Contains (Spec (CommRingCat.of A)))
  (p : Spec (CommRingCat.of A) ⟶ S)

/-- Let `C` be a bounded complex of finite projective `A`-modules. The pullback of the associated
complex on `Spec A` to the small étale site is perfect. -/
theorem isPerfect_representedDerivedAssociatedModule_Q_tilde
    (C : CochainComplex (ModuleCat.{u} A) ℤ) (hb : {i : ℤ | ¬ IsZero (C.X i)}.Finite)
    (hfin : ∀ i : ℤ, Module.Finite A (C.X i)) (hproj : ∀ i : ℤ, Module.Projective A (C.X i)) :
    (smallEtaleRingedSite B S hS (yoneda.obj (siteObject B S hS hA p))
        (isAlgebraicSpace_yoneda B S hS _)).IsPerfect
      ((representedDerivedAssociatedModule B S hS (siteObject B S hS hA p)).obj
        (DerivedCategory.Q.obj
          (((tilde.functor (CommRingCat.of A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            C))) := by
  let T := siteObject B S hS hA p
  let ε : (Spec (CommRingCat.of A)).Modules ⥤
      Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T) :=
    representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T)
  let Φ : ModuleCat.{u} A ⥤
      Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T) :=
    tilde.functor (CommRingCat.of A) ⋙ ε
  have : PreservesFiniteColimits (tilde.functor (CommRingCat.of A)) :=
    DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor (CommRingCat.of A)
  have : (tilde.functor (CommRingCat.of A)).Additive := ⟨by intros; exact tilde.map_add _ _⟩
  have : ε.Additive := additive_representedAssociatedModule B S hS T _
  have : PreservesFiniteColimits ε :=
    preservesFiniteColimits_representedAssociatedModule B S hS T _
  have : Φ.Additive := inferInstanceAs (tilde.functor (CommRingCat.of A) ⋙ ε).Additive
  have : PreservesFiniteLimits (tilde.functor (CommRingCat.of A)) :=
    AlgebraicGeometry.tilde.preservesFiniteLimits _
  have : PreservesFiniteLimits ε := preservesFiniteLimits_representedAssociatedModule B S hS T _
  have : PreservesFiniteColimits Φ := comp_preservesFiniteColimits _ _
  let e : Φ.obj (ModuleCat.of A A) ≅ SheafOfModules.unit _ :=
    ε.mapIso tildeSelf ≪≫ (representedModulePushforward B S hS T).mapIso
      (@asIso _ _ _ _ _ (_root_.AlgebraicGeometry.SmallEtale.isIso_pullbackObjUnitToUnit
        (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T) T.left.property))
  exact ⟨(Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C,
    RingedSite.isPerfectComplex_of_isStrictlyPerfect _ _
      (DCAG.SheafOfModules.isStrictlyPerfect_mapHomologicalComplex_of_finite_projective
        Φ e hb hfin hproj),
    ⟨DerivedCategory.Q.mapIso
        ((Functor.mapHomologicalComplexCompIso (Iso.refl Φ) (ComplexShape.up ℤ)).app C).symm ≪≫
      (ε.mapDerivedCategoryFactors.app _).symm⟩⟩

end AlgebraicGeometry.Space
