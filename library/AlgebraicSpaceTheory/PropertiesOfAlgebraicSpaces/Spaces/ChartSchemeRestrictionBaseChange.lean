/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSchemeRestrictionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleDirectImage
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ClosedImmersionEtaleDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.PointSetCoverLocallySurjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.Restriction
public import SchemeTheory.ProEtaleCohomology.ProEtale.Site.GeometricPointStalk
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleLocallyClosed.Basic
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Base change of the restriction of a module to a scheme

Let $U$ be an object of the big fppf site over $S$ with scheme $T$, and let $N$ be a module on the
small étale site of the algebraic space represented by $U$. The restriction of $N$ to the opens of
$T$ is the direct image of $N$ along the inclusion of the opens into the small étale site of $T$. If
$N$ is quasi-coherent, the restriction commutes with pullback along a morphism $U' → U$.

## Main definitions

* `AlgebraicGeometry.Space.restrictToChartSchemeIsoPushforward`: the restriction of a module to the
  scheme of an étale chart as a direct image.
* `AlgebraicGeometry.Space.selfOpensFunctor`, `AlgebraicGeometry.Space.selfOpensStructureMap`: the
  functor from the opens of $T$ to the étale charts of the represented space, and its map of
  structure sheaves.
* `AlgebraicGeometry.Space.restrictToChartSchemeIdEtaleChartIso`: the isomorphism between the
  restriction of $N$ and the restriction of the corresponding module on the small étale site of $T$.
* `AlgebraicGeometry.Space.restrictToChartSchemeBaseChangeIso`: the isomorphism with the pullback
  along $U' → U$, for quasi-coherent $N$.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
* [Stacks Project, Tag 0B8P](https://stacks.math.columbia.edu/tag/0B8P)
* [Stacks Project, Tag 0D31](https://stacks.math.columbia.edu/tag/0D31)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open DCAG.AmpleLocallyClosed (pullbackModule)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The restriction as a direct image -/

section Chart

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (A : SmallEtale B S hS F)
    [(openChartFunctor B S hS F A).IsContinuous
      (Opens.grothendieckTopology ↥(chartScheme A)) (SmallEtale.topology B S hS F)]

/-- The map of structure sheaves from the opens of the scheme of an étale chart to the small étale
site: the pullback of regular functions along the inclusion of each open. -/
def chartSchemeRestrictionSheafHom :
    (chartScheme A).ringCatSheaf ⟶
      ((openChartFunctor B S hS F A).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology ↥(chartScheme A)) (SmallEtale.topology B S hS F)).obj
        (smallEtaleRingSheaf B S hS F hF) :=
  ⟨chartSchemeRestrictionRingHom B S hS F A⟩

/-- If the functor from the opens of the scheme of an étale chart to the étale charts is continuous,
the restriction of a module to that scheme is its direct image along this functor. -/
def restrictToChartSchemeIsoPushforward (N : Modules.{u, u} B S hS F hF) :
    restrictToChartScheme B S hS F hF N A ≅
      (SheafOfModules.pushforward.{u} (chartSchemeRestrictionSheafHom B S hS hF A)).obj N :=
  (PresheafOfModules.sheafification (𝟙 (chartScheme A).ringCatSheaf.obj)).mapIso
      ((PresheafOfModules.pushforward (chartSchemeRestrictionRingHom B S hS F A)).mapIso
        ((SheafOfModules.forget _).mapIso
          (SheafOfModules.uliftForPresentationSelfIso.{u + 1, u, u, u, u} N))) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction
      (𝟙 (chartScheme A).ringCatSheaf.obj)).counit).app
      ((SheafOfModules.pushforward.{u} (chartSchemeRestrictionSheafHom B S hS hF A)).obj N)

end Chart

/-! ### The identity chart of a represented algebraic space -/

section Represented

variable (U : BigFppfOver B S hS)

/-- The functor that sends an open of the scheme of `U` to its étale chart of `yoneda.obj U`,
through the small étale site of that scheme. -/
abbrev selfOpensFunctor :
    (chartScheme (idEtaleChart B S hS U)).Opens ⥤ SmallEtale B S hS (yoneda.obj U) :=
  _root_.AlgebraicGeometry.SmallEtale.opensToSmallEtale (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
    (representedSmallEtaleEquivalence B S hS U).inverse

/-- The étale charts that `AlgebraicGeometry.Space.selfOpensFunctor` and
`AlgebraicGeometry.Space.openChartFunctor` give for an open of the scheme of `U` are equal. -/
theorem selfOpensFunctor_obj (O : (chartScheme (idEtaleChart B S hS U)).Opens) :
    (selfOpensFunctor B S hS U).obj O =
      (openChartFunctor B S hS (yoneda.obj U) (idEtaleChart B S hS U)).obj O :=
  ObjectProperty.FullSubcategory.ext
    (congrArg (fun g ↦ CostructuredArrow.mk
        (yoneda.map (Over.homMk (V := U) (U := Over.mk (g ≫ U.hom)) g (w := rfl)) ≫
          𝟙 (yoneda.obj U)))
      (B.inclusion.map_injective (B.inclusion.map_preimage _).symm))

/-- There is at most one morphism from an étale chart of `yoneda.obj U` to the chart of an open of
the scheme of `U`. -/
instance subsingleton_hom_selfOpensFunctor (P : SmallEtale B S hS (yoneda.obj U))
    (O : (chartScheme (idEtaleChart B S hS U)).Opens) :
    Subsingleton (P ⟶ (selfOpensFunctor B S hS U).obj O) :=
  haveI : Subsingleton ((representedSmallEtaleEquivalence B S hS U).functor.obj P ⟶
      _root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property O) :=
    _root_.AlgebraicGeometry.SmallEtale.subsingleton_hom_opensToSmallEtale
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property _ O
  (((representedSmallEtaleEquivalence B S hS U).toAdjunction.homEquiv P
    (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property O)).symm).subsingleton

/-- The functors `AlgebraicGeometry.Space.openChartFunctor` and
`AlgebraicGeometry.Space.selfOpensFunctor` are isomorphic. -/
def selfOpensFunctorIso :
    openChartFunctor B S hS (yoneda.obj U) (idEtaleChart B S hS U) ≅ selfOpensFunctor B S hS U :=
  NatIso.ofComponents (fun O ↦ eqToIso (selfOpensFunctor_obj B S hS U O).symm)
    (fun _ ↦ @Subsingleton.elim _ (subsingleton_hom_selfOpensFunctor B S hS U _ _) _ _)

/-- The functor `AlgebraicGeometry.Space.selfOpensFunctor` is continuous. -/
instance isContinuous_selfOpensFunctor :
    (selfOpensFunctor B S hS U).IsContinuous
      (Opens.grothendieckTopology ↥(chartScheme (idEtaleChart B S hS U)))
      (SmallEtale.topology B S hS (yoneda.obj U)) :=
  @Functor.isContinuous_comp _ _ _ _ _ _ _ _ _ _ _
    (_root_.AlgebraicGeometry.SmallEtale.isContinuous_opensToSmallEtale
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property)
    (isContinuous_representedSmallEtaleEquivalence_inverse B S hS U)

/-- The functor `AlgebraicGeometry.Space.openChartFunctor` at the identity chart of `yoneda.obj U`
is continuous. -/
instance isContinuous_openChartFunctor_idEtaleChart :
    (openChartFunctor B S hS (yoneda.obj U) (idEtaleChart B S hS U)).IsContinuous
      (Opens.grothendieckTopology ↥(chartScheme (idEtaleChart B S hS U)))
      (SmallEtale.topology B S hS (yoneda.obj U)) :=
  Functor.isContinuous_of_iso (selfOpensFunctorIso B S hS U).symm _ _

/-- The map of structure sheaves over `AlgebraicGeometry.Space.selfOpensFunctor`. -/
def selfOpensStructureMap :
    (chartScheme (idEtaleChart B S hS U)).ringCatSheaf ⟶
      ((selfOpensFunctor B S hS U).sheafPushforwardContinuous RingCat.{u}
          (Opens.grothendieckTopology ↥(chartScheme (idEtaleChart B S hS U)))
          (SmallEtale.topology B S hS (yoneda.obj U))).obj
        (representedStructureRingSheaf B S hS U) :=
  _root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property ≫
    ((_root_.AlgebraicGeometry.SmallEtale.opensToSmallEtale (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U)
        U.left.property).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology ↥((BigFppfOver.toScheme B S hS).obj U))
      (representedSchemeSmallEtaleTopology B S hS U)).map
      (DCAG.SheafOfModules.reindexBackSharp
        (J' := SmallEtale.topology B S hS (yoneda.obj U))
        (representedSmallEtaleEquivalence B S hS U)
        (representedSchemeStructureSheaf B S hS U))

/-- The restriction to the opens of the module on the small étale site of the scheme of `U` that
corresponds to `N` is the direct image of `N` along `AlgebraicGeometry.Space.selfOpensFunctor`. -/
def selfOpensPushforwardIso
    (N : Modules.{u, u} B S hS (yoneda.obj U)
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)) :
    (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj
        ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj N) ≅
      (SheafOfModules.pushforward.{u} (selfOpensStructureMap B S hS U)).obj N :=
  (SheafOfModules.pushforwardComp.{u}
    (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property)
    (DCAG.SheafOfModules.reindexBackSharp
      (J' := SmallEtale.topology B S hS (yoneda.obj U))
      (representedSmallEtaleEquivalence B S hS U)
      (representedSchemeStructureSheaf B S hS U))).app N

/-- Over an open of the scheme of `U`, the map of structure sheaves of the inverse of the
equivalence between the two small étale sites is the identity. -/
theorem reindexBackSharp_app_opensObj
    (O : (Opens ((BigFppfOver.toScheme B S hS).obj U))ᵒᵖ) :
    (((_root_.AlgebraicGeometry.SmallEtale.opensToSmallEtale (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U)
        U.left.property).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology ↥((BigFppfOver.toScheme B S hS).obj U))
        (representedSchemeSmallEtaleTopology B S hS U)).map
        (DCAG.SheafOfModules.reindexBackSharp
          (J' := SmallEtale.topology B S hS (yoneda.obj U))
          (representedSmallEtaleEquivalence B S hS U)
          (representedSchemeStructureSheaf B S hS U))).hom.app O = 𝟙 _ := by
  have h : (representedSmallEtaleEquivalence B S hS U).counit.app
      (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property O.unop) = 𝟙 _ :=
    @Subsingleton.elim _ (_root_.AlgebraicGeometry.SmallEtale.subsingleton_hom_opensToSmallEtale
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property _ O.unop)
      _ _
  exact (congrArg (fun k ↦ (representedSchemeStructureSheaf B S hS U).obj.map
      (Quiver.Hom.op k)) h).trans
    ((congrArg (representedSchemeStructureSheaf B S hS U).obj.map op_id).trans
      ((representedSchemeStructureSheaf B S hS U).obj.map_id _))

/-- The restriction of a module `N` on `yoneda.obj U` to the scheme of `U` is the restriction to the
opens of the corresponding module on the small étale site of that scheme (Tag 03DU). -/
def restrictToChartSchemeIdEtaleChartIso
    (N : Modules.{u, u} B S hS (yoneda.obj U)
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)) :
    restrictToChartScheme B S hS (yoneda.obj U)
        (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) N (idEtaleChart B S hS U) ≅
      (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj
        ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj N) := by
  haveI := isContinuous_openChartFunctor_idEtaleChart B S hS U
  refine restrictToChartSchemeIsoPushforward B S hS
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)
      (idEtaleChart B S hS U) N ≪≫ ?_
  refine ((SheafOfModules.pushforwardCongr₂ (selfOpensStructureMap B S hS U)
      (ψ := chartSchemeRestrictionSheafHom B S hS
        (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) (idEtaleChart B S hS U))
      (selfOpensFunctorIso B S hS U) ?_).app N).symm ≪≫
    (selfOpensPushforwardIso B S hS U N).symm
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun O ↦ ?_)
  have h : ((Functor.sheafPushforwardContinuousNatTrans (selfOpensFunctorIso B S hS U).hom
        RingCat.{u} (Opens.grothendieckTopology ↥(chartScheme (idEtaleChart B S hS U)))
        (SmallEtale.topology B S hS (yoneda.obj U))).app
        (representedStructureRingSheaf B S hS U)).hom.app O = 𝟙 _ := by
    change (representedStructureRingSheaf B S hS U).obj.map
      (eqToHom (selfOpensFunctor_obj B S hS U O.unop).symm).op = 𝟙 _
    exact (congrArg (representedStructureRingSheaf B S hS U).obj.map (eqToHom_op _)).trans
      ((eqToHom_map (representedStructureRingSheaf B S hS U).obj _).trans rfl)
  change (_ ≫ _) ≫ _ = _
  rw [reindexBackSharp_app_opensObj B S hS U O, h]
  exact (Category.comp_id _).trans (Category.comp_id _)

end Represented

/-! ### Base change -/

section BaseChange

variable {B S hS}

/-! ### Quasi-coherent modules -/

/-- A quasi-coherent module on `yoneda.obj U` corresponds to a quasi-coherent module on the small
étale site of the scheme of `U`. -/
theorem isQuasicoherentOnSite_representedSmallEtaleModuleInverse {U : BigFppfOver B S hS}
    (N : Modules.{u, u} B S hS (yoneda.obj U)
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (hN : N.IsQuasicoherentOnSite) :
    ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj N).IsQuasicoherentOnSite :=
  (isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS U
      ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj N)).1
    (SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((representedSmallEtaleModuleEquivalence B S hS U).counitIso.app N).symm hN)

/-- The restriction of a quasi-coherent module on `yoneda.obj U` to the opens of the scheme of `U`
is quasi-coherent. -/
theorem isQuasicoherent_restrictModule_representedSmallEtaleModuleInverse
    {U : BigFppfOver B S hS}
    (N : Modules.{u, u} B S hS (yoneda.obj U)
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (hN : N.IsQuasicoherentOnSite) :
    SheafOfModules.IsQuasicoherent
      ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj
        ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj N)) :=
  _root_.AlgebraicGeometry.SmallEtale.isQuasicoherent_restrictModule (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property
    ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj N)
    (isQuasicoherentOnSite_representedSmallEtaleModuleInverse N hN)

/-- A quasi-coherent module on the small étale site of the scheme of `U` is isomorphic to the
associated module of its restriction to the opens. -/
def associatedModuleRestrictModuleIsoSelf {U : BigFppfOver B S hS}
    (M : SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U))
    (hM : M.IsQuasicoherentOnSite) :
    (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj
        ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj M) ≅ M :=
  @asIso _ _ _ _ _ (_root_.AlgebraicGeometry.SmallEtale.isIso_counit (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property M hM
    (_root_.AlgebraicGeometry.SmallEtale.isQuasicoherent_restrictModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property M hM))

/-- A quasi-coherent module on the scheme of `U` is isomorphic to the restriction to the opens of
its associated module. -/
def restrictModuleAssociatedModuleIsoSelf {U : BigFppfOver B S hS}
    (𝓕 : ((BigFppfOver.toScheme B S hS).obj U).Modules)
    (h𝓕 : SheafOfModules.IsQuasicoherent 𝓕) :
    𝓕 ≅ (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj
        ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj 𝓕) :=
  @asIso _ _ _ _ _ (_root_.AlgebraicGeometry.SmallEtale.unitIsoOnQuasicoherent
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⟨𝓕, h𝓕⟩)

/-- For a morphism $r : U' → U$ and a quasi-coherent module `N` on `yoneda.obj U`, the restriction
to the scheme of $U'$ of the pullback of `N` is isomorphic to the pullback of the restriction to the
opens of the module on the small étale site of the scheme of $U$ that corresponds to `N`. -/
def restrictToChartSchemeBaseChangeIsoHead
    {U' U : BigFppfOver B S hS} (r : U' ⟶ U)
    (N : Modules.{u, u} B S hS (yoneda.obj U)
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (hN : N.IsQuasicoherentOnSite) :
    restrictToChartScheme B S hS (yoneda.obj U')
          (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U')
          ((modulePullback B S hS (representedSpaceMap B S hS r)).obj N)
          (idEtaleChart B S hS U') ≅
        (AlgebraicGeometry.Scheme.Modules.pullback (B.inclusion.map r.left)).obj
          ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
              ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj
            ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj N)) :=
  let E := representedSmallEtaleModuleEquivalence B S hS U
  let E' := representedSmallEtaleModuleEquivalence B S hS U'
  let M := (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj (E.inverse.obj N)
  let M' := (AlgebraicGeometry.Scheme.Modules.pullback (B.inclusion.map r.left)).obj M
  let A' := (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U') U'.left.property).obj M'
  (restrictToChartSchemeFunctor B S hS (yoneda.obj U')
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U') (idEtaleChart B S hS U')).mapIso
    ((modulePullback B S hS (representedSpaceMap B S hS r)).mapIso
        ((E.counitIso.app N).symm ≪≫ E.functor.mapIso (associatedModuleRestrictModuleIsoSelf
          (E.inverse.obj N)
          (isQuasicoherentOnSite_representedSmallEtaleModuleInverse N hN)).symm) ≪≫
      representedAssociatedModulePullbackIso B S hS r
        (relativelyRepresentable_yoneda_map B S hS r) M) ≪≫
    restrictToChartSchemeIdEtaleChartIso B S hS U' (E'.functor.obj A') ≪≫
    (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U') U'.left.property).mapIso (E'.unitIso.app A').symm ≪≫
    (restrictModuleAssociatedModuleIsoSelf M' (DCAG.Modules.isQuasicoherent_pullback _ _
      (isQuasicoherent_restrictModule_representedSmallEtaleModuleInverse N hN))).symm

/-- For a morphism $r : U' → U$ and a quasi-coherent module `N` on `yoneda.obj U`, the restriction
to the scheme of $U'$ of the pullback of `N` along `r` is isomorphic to the pullback of the
restriction of `N` to the scheme of $U$. -/
def restrictToChartSchemeBaseChangeIso
    {U' U : BigFppfOver B S hS} (r : U' ⟶ U)
    (N : Modules.{u, u} B S hS (yoneda.obj U)
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (hN : N.IsQuasicoherentOnSite) :
    restrictToChartScheme B S hS (yoneda.obj U')
          (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U')
          ((modulePullback B S hS (representedSpaceMap B S hS r)).obj N)
          (idEtaleChart B S hS U') ≅
        pullbackModule ((BigFppfOver.toScheme B S hS).map r)
          (restrictToChartScheme B S hS (yoneda.obj U)
            (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) N (idEtaleChart B S hS U)) :=
  restrictToChartSchemeBaseChangeIsoHead r N hN ≪≫
    (AlgebraicGeometry.Scheme.Modules.pullback (B.inclusion.map r.left)).mapIso
      (restrictToChartSchemeIdEtaleChartIso B S hS U N).symm

/-- For a morphism $r : U' → U$ and a quasi-coherent module `N` on `yoneda.obj U`, restriction to
the scheme commutes with pullback along `r`. -/
theorem nonempty_restrictToChartScheme_baseChange_of_isQuasicoherent
    {U' U : BigFppfOver B S hS} (r : U' ⟶ U)
    (N : Modules.{u, u} B S hS (yoneda.obj U)
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (hN : N.IsQuasicoherentOnSite) :
    Nonempty (restrictToChartScheme B S hS (yoneda.obj U')
          (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U')
          ((modulePullback B S hS (representedSpaceMap B S hS r)).obj N)
          (idEtaleChart B S hS U') ≅
        pullbackModule ((BigFppfOver.toScheme B S hS).map r)
          (restrictToChartScheme B S hS (yoneda.obj U)
            (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) N (idEtaleChart B S hS U))) :=
  ⟨restrictToChartSchemeBaseChangeIso r N hN⟩

end BaseChange

end AlgebraicGeometry.Space

end
