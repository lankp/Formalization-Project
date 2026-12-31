/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartPushSelfChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartZariskiIdealChartPush
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleFinitePresentation
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# The chart restriction at the identity chart of a represented algebraic space

Let `B` be a big fppf site containing a scheme `S` and let `V` be an object of the big fppf category
over `S`. Modules on the small étale site of the algebraic space `h_V` and on that of the scheme of
`V` are identified by `AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence`.

## Main results

* `AlgebraicGeometry.Space.chartPush_selfChart`: the chart restriction at the identity chart is the
  Zariski restriction `AlgebraicGeometry.SmallEtale.restrictModule` of the corresponding module.
* `AlgebraicGeometry.Space.associatedModuleChartPushSelfChartIso`: the associated module of the
  chart restriction at the identity chart is the module itself, for a quasi-coherent module.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_representedSmallEtaleModuleEquivalence_inverse`: a
  quasi-coherent module on `h_V` corresponds to a quasi-coherent module on the scheme of `V`.
* `AlgebraicGeometry.Space.associatedModuleChartZariskiIdealSheafSelfChartIso` and
  `AlgebraicGeometry.Space.representedAssociatedModuleChartZariskiIdealSheafIso`: a quasi-coherent
  sheaf of ideals of `h_V` is the associated module of its Zariski restriction
  `AlgebraicGeometry.Space.chartZariskiIdealSheaf`.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (V : BigFppfOver B S hS)

/-! ### The chart restriction at the identity chart -/

/-- The chart restriction of a module `M` on `h_V` at the identity chart is the Zariski restriction
of the module on the small étale site of the scheme of `V` that corresponds to `M`. -/
theorem chartPush_selfChart
    (M : SheafOfModules.{u} (structureRingSheaf B S hS
      ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩)) :
    chartPush B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ M
        (selfChart B S hS V) =
      (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
          (chartScheme (selfChart B S hS V))
          (chartFppfObject B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
            (selfChart B S hS V)).left.property).obj
        ((representedSmallEtaleModuleEquivalence B S hS V).inverse.obj M) := by
  have := isContinuous_opensToSmallEtale_comp_representedInverse B S hS
    ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ (selfChart B S hS V)
  have := isContinuous_chartComparisonFunctor B S hS
    ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ (selfChart B S hS V)
  set ρ := DCAG.SheafOfModules.reindexBackSharp
    (J' := SmallEtale.topology B S hS (yoneda.obj
      (chartFppfObject B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
        (selfChart B S hS V))))
    (representedSmallEtaleEquivalence B S hS
      (chartFppfObject B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
        (selfChart B S hS V)))
    (representedSchemeStructureSheaf B S hS
      (chartFppfObject B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
        (selfChart B S hS V)))
  have hring : chartComparisonRingMap B S hS
        ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ (selfChart B S hS V) =
      SheafOfModules.comparisonComp
        (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
          (chartScheme (selfChart B S hS V))
          (chartFppfObject B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
            (selfChart B S hS V)).left.property) ρ :=
    Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ rfl))
  exact (congrArg (fun φ ↦ (_root_.SheafOfModules.pushforward.{u} φ).obj M) hring).trans
    (DCAG.SheafOfModules.pushforward_pushforward_obj _ ρ M).symm

/-! ### Recovering the module from its chart restriction -/

/-- A quasi-coherent module on the small étale site of `h_V` corresponds to a quasi-coherent module
on the small étale site of the scheme of `V`. -/
theorem isQuasicoherentOnSite_representedSmallEtaleModuleEquivalence_inverse
    (M : SheafOfModules.{u} (structureRingSheaf B S hS
      ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩))
    (hM : M.IsQuasicoherentOnSite) :
    ((representedSmallEtaleModuleEquivalence B S hS V).inverse.obj M).IsQuasicoherentOnSite :=
  (isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS V
      ((representedSmallEtaleModuleEquivalence B S hS V).inverse.obj M)).1
    (SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((representedSmallEtaleModuleEquivalence B S hS V).counitIso.app M).symm hM)

/-- For a quasi-coherent module `M` on `h_V`, the associated module of the chart restriction of `M`
at the identity chart is the module on the small étale site of the scheme of `V` that corresponds to
`M`. -/
noncomputable def associatedModuleChartPushSelfChartIso
    (M : SheafOfModules.{u} (structureRingSheaf B S hS
      ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩))
    (hM : M.IsQuasicoherentOnSite) :
    (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
          (chartScheme (selfChart B S hS V))
          (chartFppfObject B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
            (selfChart B S hS V)).left.property).obj
        (chartPush B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ M
          (selfChart B S hS V)) ≅
      (representedSmallEtaleModuleEquivalence B S hS V).inverse.obj M :=
  eqToIso (congrArg
      (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
          (chartScheme (selfChart B S hS V))
          (chartFppfObject B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
            (selfChart B S hS V)).left.property).obj
      (chartPush_selfChart B S hS V M)) ≪≫
    _root_.AlgebraicGeometry.SmallEtale.counitIso
      (associatedBigEtaleSite B) (chartScheme (selfChart B S hS V))
      (chartFppfObject B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
        (selfChart B S hS V)).left.property
      ((representedSmallEtaleModuleEquivalence B S hS V).inverse.obj M)
      (isQuasicoherentOnSite_representedSmallEtaleModuleEquivalence_inverse B S hS V M hM)

/-! ### The Zariski restriction of a sheaf of ideals recovers it -/

/-- The associated module of the Zariski restriction of a quasi-coherent sheaf of ideals of `h_V` is
the module on the small étale site of the scheme of `V` that corresponds to this sheaf of ideals. -/
noncomputable def associatedModuleChartZariskiIdealSheafSelfChartIso
    (N : (SheafOfModules.unit (structureRingSheaf B S hS
      ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩)).Submodule)
    (hN : N.toSheafOfModules.IsQuasicoherentOnSite) :
    (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj V) V.left.property).obj
        (chartZariskiIdealSheaf B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ N
          (selfChart B S hS V)).toSheafOfModules ≅
      (representedSmallEtaleModuleEquivalence B S hS V).inverse.obj N.toSheafOfModules :=
  (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj V) V.left.property).mapIso
      (chartZariskiIdealSheafIsoChartPush B S hS
        ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ N (selfChart B S hS V)) ≪≫
    associatedModuleChartPushSelfChartIso B S hS V N.toSheafOfModules hN

/-- A quasi-coherent sheaf of ideals of `h_V` corresponds to the associated module of its Zariski
restriction. -/
noncomputable def representedAssociatedModuleChartZariskiIdealSheafIso
    (N : (SheafOfModules.unit (structureRingSheaf B S hS
      ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩)).Submodule)
    (hN : N.toSheafOfModules.IsQuasicoherentOnSite) :
    (representedSmallEtaleModuleEquivalence B S hS V).functor.obj
        ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj V) V.left.property).obj
          (chartZariskiIdealSheaf B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ N
            (selfChart B S hS V)).toSheafOfModules) ≅
      N.toSheafOfModules :=
  (representedSmallEtaleModuleEquivalence B S hS V).functor.mapIso
      (associatedModuleChartZariskiIdealSheafSelfChartIso B S hS V N hN) ≪≫
    (representedSmallEtaleModuleEquivalence B S hS V).counitIso.app N.toSheafOfModules

end AlgebraicGeometry.Space
