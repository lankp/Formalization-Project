/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ChartSlicePerfectness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartsCover
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackChartInjectives
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PerfectnessLocalOnSmallEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardOfSupportedPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplement
public import Preliminaries.CohomologyOnSites.Localization.RestrictionPreservesInjectivesEssentiallySmall
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.Perfect.RestrictionGeneral
public import Preliminaries.CohomologyOnSites.Perfect.SiteEquivalenceTransport
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Perfectness on the étale charts of an algebraic space

An object of `D(𝒪_X)`, for an algebraic space `X`, is perfect if its restrictions to the affine
étale charts are.  The restriction of a perfect object along an étale morphism is perfect.

## Main definitions

* `AlgebraicGeometry.Space.etaleModulePullbackChartToSpaceNatIso`: the restriction to a chart is the
  restriction to the slice followed by the equivalence with modules on the chart.

## Main results

* `AlgebraicGeometry.Space.isPerfect_over_of_isPerfect_etaleModulePullback`
* `AlgebraicGeometry.Space.isPerfect_of_forall_isAffineChart`
* `AlgebraicGeometry.Space.isPerfect_etaleModulePullback_chartToSpace`,
  `AlgebraicGeometry.Space.isPerfect_etaleModulePullback`

## References

* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u d

namespace AlgebraicGeometry.Space

attribute [local instance] RingedSite.iterHasSheafifyAll RingedSite.iterWEqAll
  RingedSite.sliceRestrictionPreservesFiniteLimits
  RingedSite.sliceRestrictionPreservesFiniteColimits

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- The derived category of the modules on a slice, as modules on the localized ringed site. -/
abbrev overRingedSiteHasDerivedCategory (W : (smallEtaleRingedSite B S hS X.1 X.2).C)
    [hW : HasDerivedCategory.{d} (SheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over W))] :
    HasDerivedCategory.{d} (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf ((smallEtaleRingedSite B S hS X.1 X.2).over W).O)) :=
  hW

attribute [local instance] overRingedSiteHasDerivedCategory

/-- The equivalence from modules on the slice at a chart to modules on the chart is additive. -/
instance additive_chartLocalizationModuleEquivalence_functor
    (W : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    (chartLocalizationModuleEquivalence B S hS X W).functor.Additive where
  map_add := by
    intros
    ext
    rfl

/-- The equivalence from modules on a chart to modules on the slice at the chart is additive. -/
instance additive_chartLocalizationModuleEquivalence_inverse
    (W : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    (chartLocalizationModuleEquivalence B S hS X W).inverse.Additive where
  map_add := by
    intros
    ext
    rfl

/-- For an equivalence `e` of abelian categories, the functors that `e` and its inverse induce on
derived categories compose to the identity. -/
private def mapDerivedCategoryUnitIso {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] (e : C ≌ D) [e.functor.Additive]
    [PreservesFiniteLimits e.functor] [PreservesFiniteColimits e.functor] [e.inverse.Additive]
    [PreservesFiniteLimits e.inverse] [PreservesFiniteColimits e.inverse] (M : DerivedCategory C) :
    e.inverse.mapDerivedCategory.obj (e.functor.mapDerivedCategory.obj M) ≅ M :=
  ((DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso e.functor e.inverse).app _).symm ≪≫
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso (e.functor ⋙ e.inverse) (𝟭 _)
      e.unitIso.symm).app _ ≪≫ (DCAG.Homology.mapDerivedCategoryIdIso).app _

/-- Let the restriction of `K` to the slice at a chart `W` be perfect as an object on the small
étale site of `W`.  Then it is perfect on the slice. -/
theorem isPerfect_over_of_isPerfect_etaleModulePullback
    (W : (smallEtaleRingedSite B S hS X.1 X.2).C)
    [HasDerivedCategory.{d} (Modules.{u, u} B S hS X.1 X.2)]
    [HasDerivedCategory.{d}
      (Modules.{u, u} B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2)]
    [hW : HasDerivedCategory.{d} (SheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over W))]
    (K : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hK : (smallEtaleRingedSite B S hS (chartSpace B S hS X W).1
        (chartSpace B S hS X W).2).IsPerfect
      ((chartLocalizationModuleEquivalence B S hS X W).functor.mapDerivedCategory.obj
        ((SheafOfModules.overFunctor.{u}
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
            W).mapDerivedCategory.obj K))) :
    ((smallEtaleRingedSite B S hS X.1 X.2).over W).IsPerfect
      ((SheafOfModules.overFunctor.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
          W).mapDerivedCategory.obj K) := by
  let E : SmallEtale B S hS (chartSpace B S hS X W).1 ≌ Over W :=
    SmallEtale.chartLocalizationEquivalence B S hS X.1 W
  have hc1 : E.functor.IsContinuous
      (smallEtaleRingedSite B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2).J
      ((smallEtaleRingedSite B S hS X.1 X.2).over W).J :=
    isContinuous_chartLocalization_chartSpace B S hS X W
  have hc2 : E.inverse.IsContinuous
      ((smallEtaleRingedSite B S hS X.1 X.2).over W).J
      (smallEtaleRingedSite B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2).J :=
    isContinuous_chartLocalizationInverse_chartSpace B S hS X W
  have hT := RingedSite.isPerfect_pushforward_of_siteEquivalence
    (Y := smallEtaleRingedSite B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2)
    (X := (smallEtaleRingedSite B S hS X.1 X.2).over W) E (hFc := hc1) (hIc := hc2) (𝟙 _) (𝟙 _)
    (hψ := IsIso.id _)
    (by ext : 2; exact rfl) (by ext : 2; exact rfl) _ hK
  have := RingedSite.pushforward_additive_of_siteEquivalence
    (Y := smallEtaleRingedSite B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2)
    (X := (smallEtaleRingedSite B S hS X.1 X.2).over W) E (hIc := hc2) (𝟙 _)
  have := RingedSite.preservesFiniteLimits_pushforward_of_siteEquivalence
    (Y := smallEtaleRingedSite B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2)
    (X := (smallEtaleRingedSite B S hS X.1 X.2).over W) E (hFc := hc1) (hIc := hc2) (𝟙 _) (𝟙 _)
    (by ext : 2; exact rfl) (by ext : 2; exact rfl)
  have := RingedSite.preservesFiniteColimits_pushforward_of_siteEquivalence
    (Y := smallEtaleRingedSite B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2)
    (X := (smallEtaleRingedSite B S hS X.1 X.2).over W) E (hFc := hc1) (hIc := hc2) (𝟙 _) (𝟙 _)
    (by ext : 2; exact rfl) (by ext : 2; exact rfl)
  exact RingedSite.IsPerfect.of_iso _ hT
    (mapDerivedCategoryUnitIso (chartLocalizationModuleEquivalence B S hS X W) _)

/-- An object `K` of `D(𝒪_X)` is perfect if its restriction to the slice at each affine étale chart
`W` is perfect as an object on the small étale site of `W`. -/
theorem isPerfect_of_forall_isAffineChart
    [HasDerivedCategory.{d} (Modules.{u, u} B S hS X.1 X.2)]
    [∀ W : (smallEtaleRingedSite B S hS X.1 X.2).C,
      HasDerivedCategory.{d}
        (Modules.{u, u} B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2)]
    [hW : ∀ W : (smallEtaleRingedSite B S hS X.1 X.2).C, HasDerivedCategory.{d} (SheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over W))]
    (K : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (h : ∀ W : (smallEtaleRingedSite B S hS X.1 X.2).C, IsAffineChart B S hS X.1 W →
      (smallEtaleRingedSite B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2).IsPerfect
        ((chartLocalizationModuleEquivalence B S hS X W).functor.mapDerivedCategory.obj
          ((SheafOfModules.overFunctor.{u}
            (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
              W).mapDerivedCategory.obj K))) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect K := by
  refine isPerfect_of_locally B S hS X.1 X.2 K fun U ↦ ⟨fun W (_ : W ⟶ U) ↦
    IsAffineChart B S hS X.1 W, generate_isAffineChart_mem_topology B S hS X U,
    fun W _ hW' ↦ ?_⟩
  exact isPerfect_over_of_isPerfect_etaleModulePullback B S hS X W K (h W hW')

/-- The étale restriction to a chart is the restriction to the slice followed by the equivalence
with modules on the chart. -/
def etaleModulePullbackChartToSpaceNatIso (W : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X W) (isEtale_chartToSpace B S hS X W) ≅
      SheafOfModules.overFunctor.{u}
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) W ⋙
        (chartLocalizationModuleEquivalence B S hS X W).functor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- If `K` in `D(𝒪_X)` is perfect, then so is its restriction to an étale chart. -/
theorem isPerfect_etaleModulePullback_chartToSpace (W : (smallEtaleRingedSite B S hS X.1 X.2).C)
    [HasDerivedCategory.{d} (Modules.{u, u} B S hS X.1 X.2)]
    [HasDerivedCategory.{d}
      (Modules.{u, u} B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2)]
    [hW : ∀ W : (smallEtaleRingedSite B S hS X.1 X.2).C, HasDerivedCategory.{d} (SheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over W))]
    (K : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hK : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect K) :
    (smallEtaleRingedSite B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2).IsPerfect
      ((etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X W)
        (isEtale_chartToSpace B S hS X W)).mapDerivedCategory.obj K) := by
  have hslice := RingedSite.isPerfect_derivedRestriction_general
    (smallEtaleRingedSite B S hS X.1 X.2) K hK W
  let E : SmallEtale B S hS (chartSpace B S hS X W).1 ≌ Over W :=
    SmallEtale.chartLocalizationEquivalence B S hS X.1 W
  have hc1 : E.functor.IsContinuous
      (smallEtaleRingedSite B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2).J
      ((smallEtaleRingedSite B S hS X.1 X.2).over W).J :=
    isContinuous_chartLocalization_chartSpace B S hS X W
  have hc2 : E.inverse.IsContinuous
      ((smallEtaleRingedSite B S hS X.1 X.2).over W).J
      (smallEtaleRingedSite B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2).J :=
    isContinuous_chartLocalizationInverse_chartSpace B S hS X W
  have hT := RingedSite.isPerfect_pushforward_of_siteEquivalence
    (X := smallEtaleRingedSite B S hS (chartSpace B S hS X W).1 (chartSpace B S hS X W).2)
    (Y := (smallEtaleRingedSite B S hS X.1 X.2).over W) E.symm (hFc := hc2) (hIc := hc1) (𝟙 _)
    (𝟙 _) (by ext : 2; exact rfl) (by ext : 2; exact rfl) (hψ := IsIso.id _) _ hslice
  refine RingedSite.IsPerfect.of_iso _ hT ?_
  exact ((DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso
      (SheafOfModules.overFunctor.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) W)
      (chartLocalizationModuleEquivalence B S hS X W).functor).app K).symm ≪≫
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (etaleModulePullbackChartToSpaceNatIso B S hS X W).symm).app K

/-- If `K` in `D(𝒪_X)` is perfect, then so is its restriction along an étale morphism `X' ⟶ X`. -/
theorem isPerfect_etaleModulePullback {X' : AlgebraicSpaces B S hS} (j : X' ⟶ X)
    (hj : IsEtale B S hS j.hom)
    [hD : ∀ Z : AlgebraicSpaces B S hS, HasDerivedCategory.{d} (Modules.{u, u} B S hS Z.1 Z.2)]
    [hDs : ∀ (Z : AlgebraicSpaces B S hS) (W : (smallEtaleRingedSite B S hS Z.1 Z.2).C),
      HasDerivedCategory.{d} (SheafOfModules.{u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O).over W))]
    (K : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hK : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect K) :
    (smallEtaleRingedSite B S hS X'.1 X'.2).IsPerfect
      ((etaleModulePullback.{u, u} B S hS j hj).mapDerivedCategory.obj K) := by
  refine isPerfect_of_forall_isAffineChart B S hS X' _ fun W _ ↦ ?_
  let W' : (smallEtaleRingedSite B S hS X.1 X.2).C := (smallEtalePostcomp B S hS j hj).obj W
  have h := isPerfect_etaleModulePullback_chartToSpace B S hS X W' K hK
  refine RingedSite.IsPerfect.of_iso _ h ?_
  let Pj := etaleModulePullback.{u, u} B S hS j hj
  let PW := etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X' W)
    (isEtale_chartToSpace B S hS X' W)
  let Ov := SheafOfModules.overFunctor.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X'.1 X'.2).O) W
  let Eq := (chartLocalizationModuleEquivalence B S hS X' W).functor
  have := etaleModulePullback_additive B S hS (chartToSpace B S hS X' W ≫ j)
    (isEtale_chartToSpace B S hS X W')
  have := preservesFiniteLimits_etaleModulePullback B S hS (chartToSpace B S hS X' W ≫ j)
    (isEtale_chartToSpace B S hS X W')
  have := preservesFiniteColimits_etaleModulePullback B S hS (chartToSpace B S hS X' W ≫ j)
    (isEtale_chartToSpace B S hS X W')
  exact (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ (Pj ⋙ PW)
      (etaleModulePullbackCompIso.{u, u} B S hS (chartToSpace B S hS X' W) j
        (isEtale_chartToSpace B S hS X' W) hj (isEtale_chartToSpace B S hS X W')).symm).app K ≪≫
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso Pj PW).app K ≪≫
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso PW (Ov ⋙ Eq)
      (etaleModulePullbackChartToSpaceNatIso B S hS X' W)).app _ ≪≫
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso Ov Eq).app _

end AlgebraicGeometry.Space
