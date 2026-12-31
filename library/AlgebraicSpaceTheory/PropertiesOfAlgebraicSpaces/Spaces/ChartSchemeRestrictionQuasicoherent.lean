/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSchemeRestrictionQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleDirectImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartModuleGlueing

/-!
# Restriction of a quasi-coherent module to the scheme of an étale chart

Let $M$ be a quasi-coherent $𝒪_X$-module. For a morphism $g : A' → A$ of étale charts of $X$, the
restriction of $M$ to the scheme of $A'$ is the pullback along $g$ of its restriction to the scheme
of $A$.

## Main definitions

* `AlgebraicGeometry.Space.openChartFunctorIso`: the isomorphism between the functors
  `AlgebraicGeometry.Space.openChartFunctor` and `AlgebraicGeometry.Space.chartComparisonFunctor`
  from opens to étale charts.
* `AlgebraicGeometry.Space.restrictToChartSchemeIsoRestrictModule`: the restriction of $M$ to the
  scheme of an étale chart as the restriction to the opens of the module on the small étale site.

## Main results

* `AlgebraicGeometry.Space.isContinuous_openChartFunctor`: the functor from opens to étale charts is
  continuous.
* `AlgebraicGeometry.Space.nonempty_pullback_restrictToChartScheme`: the statement on pullbacks
  above.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03LY](https://stacks.math.columbia.edu/tag/03LY)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### The functor from opens to étale charts -/

/-- The morphism of schemes of an equality of étale charts is the equality of their schemes. -/
theorem toScheme_map_toOver_map_eqToHom {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {P Q : SmallEtale B S hS F} (h : P = Q) (hs : chartScheme P = chartScheme Q) :
    (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map (eqToHom h))
      = eqToHom hs := by
  subst h; simp

/-- The functors `AlgebraicGeometry.Space.openChartFunctor` and
`AlgebraicGeometry.Space.chartComparisonFunctor` from the opens of the scheme of an étale chart to
the étale charts of $X$ are isomorphic. -/
def openChartFunctorIso (A : SmallEtale B S hS X.1) :
    openChartFunctor B S hS X.1 A ≅ chartComparisonFunctor B S hS X A :=
  NatIso.ofComponents
    (fun V ↦ eqToIso (openChart_eq_chartLocalization_opensObj B S hS X A V).symm)
    (fun {V' V} i ↦ by
      apply hom_ext_of_toScheme_map_eq
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
      change (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map
            (openChartHomOfLE B S hS X.1 A i.le)) ≫
          (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map
            (eqToHom (openChart_eq_chartLocalization_opensObj B S hS X A V).symm)) =
        (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map
            (eqToHom (openChart_eq_chartLocalization_opensObj B S hS X A V').symm)) ≫
          (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map
            (openChartOfComparisonHom B S hS X A i.le))
      rw [toScheme_map_toOver_map_eqToHom B S hS
          (openChart_eq_chartLocalization_opensObj B S hS X A V).symm rfl,
        toScheme_map_toOver_map_eqToHom B S hS
          (openChart_eq_chartLocalization_opensObj B S hS X A V').symm rfl,
        toScheme_map_toOver_map_openChartOfComparisonHom]
      change (chartScheme A).homOfLE i.le ≫ 𝟙 _ = 𝟙 _ ≫ (chartScheme A).homOfLE i.le
      simp)

/-- The functor from the opens of the scheme of an étale chart to the étale charts of $X$ is
continuous. -/
theorem isContinuous_openChartFunctor (A : SmallEtale B S hS X.1) :
    (openChartFunctor B S hS X.1 A).IsContinuous
      (Opens.grothendieckTopology ↥(chartScheme A)) (SmallEtale.topology B S hS X.1) :=
  Functor.isContinuous_of_iso (openChartFunctorIso B S hS X A).symm _ _

/-! ### The restriction as a direct image -/

/-- The restriction of `M` to the scheme of an étale chart is its direct image along
`AlgebraicGeometry.Space.chartComparisonFunctor`. -/
def restrictToChartSchemeIsoChartComparison (M : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (A : SmallEtale B S hS X.1) :
    restrictToChartScheme B S hS X.1 X.2 M A ≅
      (SheafOfModules.pushforward.{u} (chartComparisonRingMap B S hS X A)).obj M := by
  haveI := isContinuous_openChartFunctor B S hS X A
  refine restrictToChartSchemeIsoPushforward B S hS X.2 A M ≪≫
    ((SheafOfModules.pushforwardCongr₂ (chartComparisonRingMap B S hS X A)
      (ψ := chartSchemeRestrictionSheafHom B S hS X.2 A)
      (openChartFunctorIso B S hS X A) ?_).app M).symm
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun O ↦ ?_)
  have h₁ : (((SmallEtale.opensToSmallEtale (associatedBigEtaleSite B) (chartScheme A)
            (chartFppfObject B S hS X A).left.property ⋙
          (representedSmallEtaleEquivalence B S hS
            (chartFppfObject B S hS X A)).inverse).sheafPushforwardContinuous RingCat.{u}
          (Opens.grothendieckTopology ↥(chartScheme A))
          (SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))).map
        (chartComparisonRingMapEtale B S hS X A)).hom.app O = 𝟙 _ :=
    Category.id_comp (𝟙 _)
  have h₂ : ((Functor.sheafPushforwardContinuousNatTrans (openChartFunctorIso B S hS X A).hom
          RingCat.{u} (Opens.grothendieckTopology ↥(chartScheme A))
          (SmallEtale.topology B S hS X.1)).app (structureRingSheaf B S hS X)).hom.app O
      = 𝟙 _ := by
    change (structureRingSheaf B S hS X).obj.map
      (eqToHom (openChart_eq_chartLocalization_opensObj B S hS X A O.unop).symm).op = 𝟙 _
    exact (congrArg (structureRingSheaf B S hS X).obj.map (eqToHom_op _)).trans
      ((eqToHom_map (structureRingSheaf B S hS X).obj _).trans rfl)
  change ((_ ≫ _) ≫ _) ≫ _ = _
  rw [reindexBackSharp_app_opensObj B S hS (chartFppfObject B S hS X A) O, h₁, h₂]
  exact ((Category.comp_id _).trans (Category.comp_id _)).trans (Category.comp_id _)

/-- The restriction of a quasi-coherent module `M` to the scheme of an étale chart is the
restriction to the opens of the corresponding module on the small étale site of that scheme. -/
def restrictToChartSchemeIsoRestrictModule
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X)) (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    restrictToChartScheme B S hS X.1 X.2 M A ≅
      (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A) :=
  restrictToChartSchemeIsoChartComparison B S hS X M A ≪≫
    eqToIso (restrictModule_chartSchemeEtaleModule_eq_pushforward B S hS X M hM A).symm

/-! ### Pullback along a morphism of étale charts -/

/-- The pullback of `M` to an étale chart is its restriction to the small étale site of the chart.
-/
def chartModuleRestrictionIsoChartSmallEtaleRestriction
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X)) (A : SmallEtale B S hS X.1) :
    (chartModuleRestriction B S hS X A).obj M ≅ chartSmallEtaleRestriction B S hS X M A :=
  (modulePullbackIsoEtaleModulePullback B S hS (chartToSpace B S hS X A)
    (isEtale_chartToSpace B S hS X A)).app M

/-- For a morphism $g : A' → A$ of étale charts, the pullback along `g` of the restriction of `M` to
`A` is its restriction to $A'$, on the small étale sites of the charts (Tag 03LY). -/
def chartSmallEtaleRestrictionPullbackIso
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))
    {A' A : SmallEtale B S hS X.1} (g : A' ⟶ A) :
    (modulePullback B S hS (chartMap B S hS X g)).obj (chartSmallEtaleRestriction B S hS X M A) ≅
      chartSmallEtaleRestriction B S hS X M A' :=
  (chartModuleInverseImage B S hS X g).mapIso
      (chartModuleRestrictionIsoChartSmallEtaleRestriction B S hS X M A).symm ≪≫
    (chartModuleRestrictionComp B S hS X g).app M ≪≫
    chartModuleRestrictionIsoChartSmallEtaleRestriction B S hS X M A'

/-- The restriction of `M` to the scheme of an étale chart is the restriction, at the identity
chart, of the module on the small étale site of the represented algebraic space. -/
def restrictToChartSchemeIsoIdEtaleChart
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X)) (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    restrictToChartScheme B S hS X.1 X.2 M A ≅
      restrictToChartScheme B S hS (yoneda.obj (chartFppfObject B S hS X A))
        (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS (chartFppfObject B S hS X A))
        (chartSmallEtaleRestriction B S hS X M A)
        (idEtaleChart B S hS (chartFppfObject B S hS X A)) :=
  restrictToChartSchemeIsoRestrictModule B S hS X M hM A ≪≫
    (restrictToChartSchemeIdEtaleChartIso B S hS (chartFppfObject B S hS X A)
      (chartSmallEtaleRestriction B S hS X M A)).symm

/-- For a morphism $g : A' → A$ of étale charts, the pullback along `g` of the restriction of a
quasi-coherent module `M` to the scheme of `A` is its restriction to the scheme of $A'$. -/
theorem nonempty_pullback_restrictToChartScheme
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X)) (hM : M.IsQuasicoherentOnSite)
    {A' A : SmallEtale B S hS X.1} (g : A' ⟶ A) :
    Nonempty ((Scheme.Modules.pullback (chartSchemeMap g)).obj
        (restrictToChartScheme B S hS X.1 X.2 M A) ≅
      restrictToChartScheme B S hS X.1 X.2 M A') := by
  obtain ⟨e⟩ := nonempty_restrictToChartScheme_baseChange_of_isQuasicoherent
    ((SmallEtale.toOver B S hS X.1).map g) (chartSmallEtaleRestriction B S hS X M A)
    (isQuasicoherentOnSite_chartSmallEtaleRestriction B S hS X M hM A)
  refine ⟨(Scheme.Modules.pullback (chartSchemeMap g)).mapIso
      (restrictToChartSchemeIsoIdEtaleChart B S hS X M hM A) ≪≫ e.symm ≪≫ ?_ ≪≫
    (restrictToChartSchemeIsoIdEtaleChart B S hS X M hM A').symm⟩
  exact (restrictToChartSchemeFunctor B S hS
      (yoneda.obj (chartFppfObject B S hS X A'))
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS (chartFppfObject B S hS X A'))
      (idEtaleChart B S hS (chartFppfObject B S hS X A'))).mapIso
    (chartSmallEtaleRestrictionPullbackIso B S hS X M g)

end AlgebraicGeometry.Space

end
