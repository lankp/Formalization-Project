/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionStructureMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import Preliminaries.CommutativeAlgebra.Kaehler.JacobiZariski
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Transport
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleAssociatedSections
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCounit
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import SchemeTheory.MorphismsOfSchemes.Unramified.Differentials
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic
public import SchemeTheory.TopologiesOnSchemes.ZariskiQuasicoherentSheaf

/-!
# Quasi-coherent modules on a representable algebraic space

## Main definitions

* `AlgebraicGeometry.Space.representedSchemeSmallEtaleTopology`: the étale topology of the small
  étale site of the scheme `U`.
* `AlgebraicGeometry.Space.representedSchemeStructureSheaf`: the structure sheaf of the small étale
  site of the scheme `U`.
* `AlgebraicGeometry.Space.representedStructureRingSheaf`: the structure sheaf of the small étale
  site of `yoneda.obj U`, as a sheaf of rings.
* `AlgebraicGeometry.Space.representedSmallEtaleModule`: a module on the small étale site of the
  scheme `U`, as a module on that of `yoneda.obj U`.
* `AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence`: the modules on the small étale
  site of the scheme `U` are those on that of `yoneda.obj U`.
* `AlgebraicGeometry.Space.representedQuasicoherentEquivalence`: the quasi-coherent modules on the
  small étale site of the scheme `U` are those on that of `yoneda.obj U`.
* `AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence`: the quasi-coherent modules on
  the scheme `U` are those on the small étale site of `yoneda.obj U`.
* `AlgebraicGeometry.Space.representedQuasicoherentSheavesEquivalence`: the quasi-coherent modules
  on the scheme `U` are those on the algebraic space `yoneda.obj U`.
* `AlgebraicGeometry.Space.chartSmallEtaleQcoh`: the restriction of a quasi-coherent module to an
  étale chart, as a quasi-coherent module on the small étale site of the chart.
* `AlgebraicGeometry.Space.chartSchemeQcoh`: the restriction of a quasi-coherent module to an étale
  chart, as a quasi-coherent module on the scheme.
* `AlgebraicGeometry.Space.chartSchemeModule`: the module on the scheme of `chartSchemeQcoh`.

## Main results

* `AlgebraicGeometry.Space.isDenseSubsite_representedSmallEtaleEquivalence_functor`: the functor
  `representedSmallEtaleEquivalence` is a dense subsite.
* `AlgebraicGeometry.Space.isCocontinuous_representedSmallEtaleEquivalence_inverse`: the inverse of
  `representedSmallEtaleEquivalence` is cocontinuous.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_representedSmallEtaleModule_iff`: the module
  `representedSmallEtaleModule U M` is quasi-coherent if and only if `M` is.
* `AlgebraicGeometry.Space.isQuasicoherent_chartSchemeModule`: the module `chartSchemeModule` is
  quasi-coherent.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (U : BigFppfOver B S hS)

/-- The étale topology of the small étale site of the scheme `U`. -/
abbrev representedSchemeSmallEtaleTopology :=
  _root_.AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property

/-- The structure sheaf of the small étale site of the scheme `U`. -/
noncomputable abbrev representedSchemeStructureSheaf :
    Sheaf (representedSchemeSmallEtaleTopology B S hS U) RingCat.{u} :=
  _root_.AlgebraicGeometry.SmallEtale.structureSheaf (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property

/-- The structure sheaf of the small étale site of `yoneda.obj U`, as a sheaf of rings. -/
noncomputable abbrev representedStructureRingSheaf :
    Sheaf (SmallEtale.topology B S hS (yoneda.obj U)) RingCat.{u} :=
  (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
    (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)).O)

/-- The functor `representedSmallEtaleEquivalence` is a dense subsite. -/
instance isDenseSubsite_representedSmallEtaleEquivalence_functor :
    (representedSmallEtaleEquivalence B S hS U).functor.IsDenseSubsite
      (SmallEtale.topology B S hS (yoneda.obj U))
      (representedSchemeSmallEtaleTopology B S hS U) := by
  rw [← representedSmallEtaleEquivalence_topology B S hS U]
  infer_instance

/-- The inverse of `representedSmallEtaleEquivalence` is cocontinuous. -/
instance isCocontinuous_representedSmallEtaleEquivalence_inverse :
    (representedSmallEtaleEquivalence B S hS U).inverse.IsCocontinuous
      (representedSchemeSmallEtaleTopology B S hS U)
      (SmallEtale.topology B S hS (yoneda.obj U)) :=
  (Adjunction.isCocontinuous_iff_coverPreserving
      (representedSchemeSmallEtaleTopology B S hS U)
      (SmallEtale.topology B S hS (yoneda.obj U))
      (representedSmallEtaleEquivalence B S hS U).symm.toAdjunction).2
    (Functor.IsDenseSubsite.coverPreserving
      (G := (representedSmallEtaleEquivalence B S hS U).functor)
      (J := SmallEtale.topology B S hS (yoneda.obj U))
      (K := representedSchemeSmallEtaleTopology B S hS U))

/-- A module on the small étale site of the scheme `U`, as a module on that of `yoneda.obj U`. -/
noncomputable def representedSmallEtaleModule
    (M : SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U)) :
    SheafOfModules.{u} (representedStructureRingSheaf B S hS U) :=
  (SheafOfModules.pushforward.{u}
    (𝟙 (DCAG.SheafOfModules.reindexRing (SmallEtale.topology B S hS (yoneda.obj U))
      (representedSmallEtaleEquivalence B S hS U)
      (representedSchemeStructureSheaf B S hS U)))).obj M

/-- The modules on the small étale site of the scheme `U` are those on that of `yoneda.obj U`. -/
noncomputable def representedSmallEtaleModuleEquivalence :
    SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U) ≌
      SheafOfModules.{u} (representedStructureRingSheaf B S hS U) :=
  DCAG.SheafOfModules.reindexEquivalence (representedSmallEtaleEquivalence B S hS U)
    (representedSchemeStructureSheaf B S hS U)

/-- The module `representedSmallEtaleModule U M` is quasi-coherent if and only if `M` is. -/
theorem isQuasicoherentOnSite_representedSmallEtaleModule_iff
    (M : SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U)) :
    (representedSmallEtaleModule B S hS U M).IsQuasicoherentOnSite ↔
      M.IsQuasicoherentOnSite :=
  DCAG.SheafOfModules.isQuasicoherentOnSite_reindex_iff
    (representedSmallEtaleEquivalence B S hS U) (representedSchemeStructureSheaf B S hS U) M

/-- The quasi-coherent modules correspond under `representedSmallEtaleModuleEquivalence`. -/
theorem inverseImage_isQuasicoherentOnSite_representedSmallEtaleModuleEquivalence :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          (representedStructureRingSheaf B S hS U)).inverseImage
        (representedSmallEtaleModuleEquivalence B S hS U).functor =
      SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (representedSchemeStructureSheaf B S hS U) := by
  funext M
  exact propext (isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS U M)

/-- The quasi-coherent modules on the small étale site of the scheme `U` are those on that of
`yoneda.obj U`. -/
noncomputable def representedQuasicoherentEquivalence :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (representedSchemeStructureSheaf B S hS U)).FullSubcategory ≌
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (representedStructureRingSheaf B S hS U)).FullSubcategory :=
  (representedSmallEtaleModuleEquivalence B S hS U).congrFullSubcategory
    (inverseImage_isQuasicoherentOnSite_representedSmallEtaleModuleEquivalence B S hS U)

/-- The quasi-coherent modules on the scheme `U` are those on the small étale site of `yoneda.obj
U`. -/
noncomputable def representedQuasicoherentSchemeEquivalence :
    (SheafOfModules.isQuasicoherent
        ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf).FullSubcategory ≌
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (representedStructureRingSheaf B S hS U)).FullSubcategory :=
  (_root_.AlgebraicGeometry.SmallEtale.associatedModuleEquivalence' (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).trans
    (representedQuasicoherentEquivalence B S hS U)

/-- The quasi-coherent modules on the scheme `U` are those on the algebraic space `yoneda.obj U`. -/
noncomputable def representedQuasicoherentSheavesEquivalence :
    (SheafOfModules.isQuasicoherent
        ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf).FullSubcategory ≌
      Space.QuasicoherentSheaves.{u, u} B S hS (yoneda.obj U)
        (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) :=
  representedQuasicoherentSchemeEquivalence B S hS U

end AlgebraicGeometry.Space

/-! ### Restricting a quasi-coherent module to the Zariski site of a chart -/

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The restriction of a quasi-coherent module to an étale chart, as a quasi-coherent module on the
small étale site of the chart. -/
noncomputable def chartSmallEtaleQcoh
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (V : SmallEtale B S hS X.1) :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (chartStructureRingSheaf B S hS X V)).FullSubcategory :=
  ⟨chartSmallEtaleRestriction B S hS X M V,
    isQuasicoherentOnSite_chartSmallEtaleRestriction B S hS X M hM V⟩

/-- The restriction of a quasi-coherent module to an étale chart, as a quasi-coherent module on the
scheme. -/
noncomputable def chartSchemeQcoh
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (V : SmallEtale B S hS X.1) :
    (SheafOfModules.isQuasicoherent (chartScheme V).ringCatSheaf).FullSubcategory :=
  (representedQuasicoherentSchemeEquivalence B S hS
      ((SmallEtale.toOver B S hS X.1).obj V)).inverse.obj
    (chartSmallEtaleQcoh B S hS X M hM V)

/-- The module on the scheme of `chartSchemeQcoh`. -/
noncomputable def chartSchemeModule
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (V : SmallEtale B S hS X.1) :
    AlgebraicGeometry.Scheme.Modules (chartScheme V) :=
  (chartSchemeQcoh B S hS X M hM V).obj

/-- The module `chartSchemeModule` is quasi-coherent. -/
theorem isQuasicoherent_chartSchemeModule
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (V : SmallEtale B S hS X.1) :
    SheafOfModules.IsQuasicoherent (chartSchemeModule B S hS X M hM V) :=
  (chartSchemeQcoh B S hS X M hM V).property

end AlgebraicGeometry.Space

end
