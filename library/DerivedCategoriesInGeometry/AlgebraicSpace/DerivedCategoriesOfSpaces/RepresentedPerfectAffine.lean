/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RepresentedPerfectAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalenceStandard
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedPerfect
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleSmallModelPullbackExact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePerfectGenerator
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonGeneration
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison
public import SchemeTheory.MorphismsOfSchemes.Conormal.AffineSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartPushSelfChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RepresentedChartZariskiIdeal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialImage
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentials
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismKernelIdeal
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ConormalAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.IdealSheafPowers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcompSlice
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.KernelIdealEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.KernelIdealSheafIsoInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenRestriction
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DenseOpenAgreement
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartPushBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ConstructiblePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeAdjunction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.LeftQuasiInverse
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.UnitIdeal
public import Mathlib
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingCategory.GlueingDatum
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingCategory.Adjunction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Basic
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Exact
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Modules
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.BaseChange
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.MainTheorem
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZeroExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparison
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.Exactness
public import Preliminaries.DerivedCategories.AdmissibleSubcategories
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.SupportedSectionsCanonicalMaps
public import Preliminaries.SetTheory.Coverings
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SetTheory.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Preliminaries.Topology.Dimension.KrullSupplement
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparisonSupplement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleStructureSheafPerfect
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.MapOutOfALocallyConstantComplex

/-!
# Perfect objects on an affine scheme stay perfect on its represented algebraic space

Let `A` be a ring and let `T` be the object `Spec A` of the big fppf site. For a perfect object
`E` of `D(𝒪_{Spec A})`, the object `ε^*E` of `D(𝒪_{h_T})`, the pullback to the small étale site
of the represented algebraic space `h_T`, is perfect. This is the direction "`E` perfect ⟹ `ε^*E`
perfect" of Stacks 08HG, read on the small étale site of the algebraic space `h_T` (rather than on
the small étale site of the scheme, where
`AlgebraicGeometry.SmallEtale.perfectToAssociatedModule_of_slice_exact` proves it), for an affine
scheme `T`.

## Main results

* `AlgebraicGeometry.Space.isPerfect_representedDerivedAssociatedModule_Q_tilde`: for a bounded
  complex `C` of finite projective `A`-modules, `ε^*(C̃)` is perfect.

## Implementation notes

The functor `M ↦ ε^*(M̃)` from `A`-modules to modules on the small étale site of `h_T` is additive,
right exact and carries `A` to the structure sheaf, so it carries a bounded complex of finite
projective modules to a strictly perfect complex. A perfect object of `D(𝒪_{Spec A})` has
quasi-coherent cohomology, so it is `M̃` for an object `M` of `D(A)` (Stacks 06Z0), which is
perfect by Stacks 08EB, that is, represented by a bounded complex of finite projective modules.

## References

* [Stacks Project, Tag 08HG](https://stacks.math.columbia.edu/tag/08HG)
* [Stacks Project, Tag 08EB](https://stacks.math.columbia.edu/tag/08EB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

attribute [local instance]
  _root_.AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModule

attribute [local instance 10000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] (hA : B.Contains (Spec (CommRingCat.of A)))
  (p : Spec (CommRingCat.of A) ⟶ S)

/-- **`ε^*` of a bounded complex of finite projective modules is perfect.** For a bounded
complex `C` of finite projective `A`-modules, the image under `ε^* : D(𝒪_{Spec A}) ⥤ D(𝒪_{h_T})`
of the complex of associated sheaves `C̃` is a perfect object: it is represented by the image of
`C` under the additive right exact functor `M ↦ ε^*(M̃)`, which carries `A` to the structure
sheaf, and that complex is strictly perfect. -/
theorem isPerfect_representedDerivedAssociatedModule_Q_tilde
    (C : CochainComplex (ModuleCat.{u} A) ℤ) (hb : {i : ℤ | ¬ IsZero (C.X i)}.Finite)
    (hfin : ∀ i : ℤ, Module.Finite A (C.X i)) (hproj : ∀ i : ℤ, Module.Projective A (C.X i)) :
    (smallEtaleRingedSite B S hS (yoneda.obj (BigFppfOver.mk B S hS hA p))
        (isAlgebraicSpace_yoneda B S hS _)).IsPerfect
      ((representedDerivedAssociatedModule B S hS (BigFppfOver.mk B S hS hA p)).obj
        (DerivedCategory.Q.obj
          (((tilde.functor (CommRingCat.of A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            C))) := by
  let T := BigFppfOver.mk B S hS hA p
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
