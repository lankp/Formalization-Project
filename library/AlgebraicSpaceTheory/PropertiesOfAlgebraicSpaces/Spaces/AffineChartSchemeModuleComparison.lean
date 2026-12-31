/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartSchemeModuleComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.RingedToposHom
public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.Descent.AssociatedModule.FullOnFree
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSpaceGlobalPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleComparison
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction

/-!
# Quasi-coherent modules on an affine étale chart

## Main definitions

* `AlgebraicGeometry.Space.representedModuleEquivalence`: the modules on the small étale site of the
  scheme `U` are those on the small étale site of `yoneda.obj U`.
* `AlgebraicGeometry.Space.representedAssociatedModuleQcoh`: the functor
  `representedAssociatedModule` on quasi-coherent modules.
* `AlgebraicGeometry.Space.fullyFaithfulRepresentedAssociatedModuleQcoh`: the functor
  `representedAssociatedModuleQcoh` is fully faithful.

## Main results

* `AlgebraicGeometry.Space.representedStructureMap_counit_whiskerRight`: the two homomorphisms of
  structure sheaves are compatible with the counit of `representedSmallEtaleEquivalence`.
* `AlgebraicGeometry.Space.representedStructureMap_unit_whiskerRight`: the two homomorphisms of
  structure sheaves are compatible with the unit of `representedSmallEtaleEquivalence`.
* `AlgebraicGeometry.Space.hasGlobalPresentation_representedModuleRestriction`: the functor
  `representedModuleRestriction` preserves modules with a global presentation.
* `AlgebraicGeometry.Space.exists_isQuasicoherent_iso_representedAssociatedModule`: a module on
  `yoneda.obj U` with a global presentation comes from a quasi-coherent module on the scheme `U`.
* `AlgebraicGeometry.Space.exists_isQuasicoherent_iso_etaleModulePullback_of_isAffine`: the
  restriction of a quasi-coherent module to an affine étale chart comes from a quasi-coherent module
  on the scheme of the chart.
* `AlgebraicGeometry.Space.exists_isQuasicoherent_iso_over_of_isAffine`: the statement of
  `exists_isQuasicoherent_iso_etaleModulePullback_of_isAffine` for the restriction to the
  localization at the chart.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u t

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The equivalence of module categories of a represented algebraic space -/

section Represented

variable (U : BigFppfOver B S hS)

/-- The two homomorphisms of structure sheaves are compatible with the counit of
`representedSmallEtaleEquivalence`. -/
theorem representedStructureMap_counit_whiskerRight :
    Functor.whiskerRight (NatTrans.op (representedSmallEtaleEquivalence B S hS U).counit)
        (_root_.AlgebraicGeometry.SmallEtale.structureSheaf (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj =
      (representedStructureMapInverse B S hS U).hom ≫
        (representedSmallEtaleEquivalence B S hS U).inverse.op.whiskerLeft
          (representedStructureMap B S hS U).hom := by
  ext : 2
  exact rfl

/-- The two homomorphisms of structure sheaves are compatible with the unit of
`representedSmallEtaleEquivalence`. -/
theorem representedStructureMap_unit_whiskerRight :
    (representedStructureMap B S hS U).hom ≫
        (representedSmallEtaleEquivalence B S hS U).functor.op.whiskerLeft
          (representedStructureMapInverse B S hS U).hom ≫
        Functor.whiskerRight (NatTrans.op (representedSmallEtaleEquivalence B S hS U).unit)
          (ringStructureSheaf B S hS (yoneda.obj U)).obj =
      𝟙 (ringStructureSheaf B S hS (yoneda.obj U)).obj := by
  ext : 2
  exact rfl

/-- The modules on the small étale site of the scheme `U` are those on the small étale site of
`yoneda.obj U`. -/
noncomputable def representedModuleEquivalence :
    SheafOfModules.{t} (_root_.AlgebraicGeometry.SmallEtale.structureSheaf
        (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property) ≌
      SheafOfModules.{t} (ringStructureSheaf B S hS (yoneda.obj U)) :=
  SheafOfModules.pushforwardPushforwardEquivalence
    (representedSmallEtaleEquivalence B S hS U)
    (representedStructureMap B S hS U) (representedStructureMapInverse B S hS U)
    (representedStructureMap_counit_whiskerRight B S hS U)
    (representedStructureMap_unit_whiskerRight B S hS U)

/-- The functor `representedModuleRestriction` preserves modules with a global presentation. -/
theorem hasGlobalPresentation_representedModuleRestriction
    (N : SheafOfModules.{u} (ringStructureSheaf B S hS (yoneda.obj U)))
    (h : N.HasGlobalPresentation) :
    ((representedModuleRestriction B S hS U).obj N).HasGlobalPresentation := by
  let ψ := representedStructureMapInverse B S hS U
  let F₀ := SheafOfModules.pushforward.{u} ψ
  let F := SheafOfModules.pushforward.{u + 1} ψ
  have hFadj : F.IsLeftAdjoint :=
    (representedModuleEquivalence.{u, u + 1} B S hS U).symm.isLeftAdjoint_functor
  exact DCAG.SheafOfModules.hasGlobalPresentation_map (F₀ := F₀) (F := F) _
    (DCAG.SheafOfModules.pushforwardUliftIso.{u + 1, u, u, u, u + 1} ψ
      (SheafOfModules.unit (ringStructureSheaf B S hS (yoneda.obj U))))
    (DCAG.SheafOfModules.pushforwardUliftIso.{u + 1, u, u, u, u + 1} ψ N) h

/-- A module on `yoneda.obj U` with a global presentation comes from a quasi-coherent module on the
scheme `U`. -/
theorem exists_isQuasicoherent_iso_representedAssociatedModule
    (hU : IsAlgebraicSpace B S hS (yoneda.obj U))
    (N : Modules.{u, u} B S hS (yoneda.obj U) hU) (h : N.HasGlobalPresentation) :
    ∃ G : ((BigFppfOver.toScheme B S hS).obj U).Modules, G.IsQuasicoherent ∧
      Nonempty ((representedAssociatedModule B S hS U hU).obj G ≅ N) := by
  obtain ⟨G, hG, ⟨e⟩⟩ :=
    _root_.AlgebraicGeometry.SmallEtale.exists_isQuasicoherent_iso_associatedModule_of_presentation
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property
      (DCAG.SheafOfModules.nonempty_presentation_of_hasGlobalPresentation
        (hasGlobalPresentation_representedModuleRestriction B S hS U N h)).some
  exact ⟨G, hG, ⟨(representedModulePushforward B S hS U).mapIso e ≪≫
    (representedModuleEquivalence.{u, u} B S hS U).counitIso.app N⟩⟩

/-! ### Full faithfulness of the comparison -/

/-- The functor `representedAssociatedModule` on quasi-coherent modules. -/
noncomputable def representedAssociatedModuleQcoh :
    (SheafOfModules.isQuasicoherent
        ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf).FullSubcategory ⥤
      SheafOfModules.{u} (ringStructureSheaf B S hS (yoneda.obj U)) :=
  _root_.AlgebraicGeometry.SmallEtale.associatedModuleQcoh (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
    representedModulePushforward B S hS U

/-- The functor `representedAssociatedModuleQcoh` is fully faithful. -/
noncomputable def fullyFaithfulRepresentedAssociatedModuleQcoh :
    (representedAssociatedModuleQcoh B S hS U).FullyFaithful :=
  (_root_.AlgebraicGeometry.SmallEtale.fullyFaithfulAssociatedModuleQcoh'
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property).comp
    (representedModuleEquivalence.{u, u} B S hS U).fullyFaithfulFunctor

end Represented

/-! ### The comparison at an affine étale chart -/

section Chart

variable (X : AlgebraicSpaces B S hS)

/-- The restriction of a quasi-coherent module to an affine étale chart comes from a quasi-coherent
module on the scheme of the chart. -/
theorem exists_isQuasicoherent_iso_etaleModulePullback_of_isAffine
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite)
    (W : SmallEtale B S hS X.1)
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj W))) :
    ∃ G : ((BigFppfOver.toScheme B S hS).obj
        ((SmallEtale.toOver B S hS X.1).obj W)).Modules, G.IsQuasicoherent ∧
      Nonempty ((representedAssociatedModule B S hS
          ((SmallEtale.toOver B S hS X.1).obj W) (chartSpace B S hS X W).2).obj G ≅
        (etaleModulePullback B S hS (chartToSpace B S hS X W)
          (isEtale_chartToSpace B S hS X W)).obj M) :=
  exists_isQuasicoherent_iso_representedAssociatedModule B S hS
    ((SmallEtale.toOver B S hS X.1).obj W) (chartSpace B S hS X W).2 _
    (hasGlobalPresentation_etaleModulePullback_chartToSpace B S hS X M W
      (hasGlobalPresentation_over_of_isAffine B S hS X M hM W hW))

/-- The statement of `exists_isQuasicoherent_iso_etaleModulePullback_of_isAffine` for the
restriction to the localization at the chart. -/
theorem exists_isQuasicoherent_iso_over_of_isAffine
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite)
    (W : SmallEtale B S hS X.1)
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj W))) :
    ∃ G : ((BigFppfOver.toScheme B S hS).obj
        ((SmallEtale.toOver B S hS X.1).obj W)).Modules, G.IsQuasicoherent ∧
      Nonempty ((representedAssociatedModule B S hS
          ((SmallEtale.toOver B S hS X.1).obj W) (chartSpace B S hS X W).2).obj G ≅
        chartSmallEtaleRestriction B S hS X M W) :=
  exists_isQuasicoherent_iso_etaleModulePullback_of_isAffine B S hS X M hM W hW

end Chart

end AlgebraicGeometry.Space

end
