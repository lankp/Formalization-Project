/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartRestrictionSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent

/-!
# Sections and quasi-coherence of the restriction of a module to an étale chart

Let $M$ be an $𝒪_X$-module and $A$ an étale chart of $X$, with scheme $T$. The presheaf of sections
of $M$ over the opens of $T$ is a sheaf. So it is the restriction of $M$ to $A$, and its global
sections are $M(A)$. If $M$ is quasi-coherent, so is its restriction.

## Main definitions

* `AlgebraicGeometry.Space.chartSchemeSmallEtaleModule`: the restriction of $M$ to the small étale
  site of $T$.
* `AlgebraicGeometry.Space.chartRestrictionSheaf`: the restriction of $M$ to the opens of $T$,
  without sheafification.
* `AlgebraicGeometry.Space.chartOpensHom`: the inclusion of an open of $T$, as a morphism of étale
  charts of $X$.
* `AlgebraicGeometry.Space.chartRestrictionSheafTopEquiv`: the isomorphism of $M(A)$ with the global
  sections of the restriction.

## Main results

* `AlgebraicGeometry.Space.restrictToChartIsoChartRestrictionSheaf`: the restriction of $M$ to $A$
  is isomorphic to `AlgebraicGeometry.Space.chartRestrictionSheaf`.
* `AlgebraicGeometry.Space.isQuasicoherent_restrictToChart`: the restriction of a quasi-coherent
  $𝒪_X$-module to an étale chart is quasi-coherent.

## References

* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-! ### The restriction without sheafification -/

/-- The restriction of an $𝒪_X$-module to the small étale site of the scheme of an étale chart, with
the universe of its sections raised as in `AlgebraicGeometry.Space.restrictToChart`. -/
noncomputable def chartSchemeSmallEtaleModule (M : Modules.{u, u} B S hS X.1 X.2)
    (A : SmallEtale B S hS X.1) :
    SheafOfModules.{u} (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A)) :=
  (representedSmallEtaleModuleEquivalence B S hS (chartFppfObject B S hS X A)).inverse.obj
    (chartSmallEtaleRestriction B S hS X
      (SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u} M) A)

/-- The restriction of an $𝒪_X$-module to the opens of the scheme of an étale chart, without
sheafification. -/
noncomputable def chartRestrictionSheaf (M : Modules.{u, u} B S hS X.1 X.2)
    (A : SmallEtale B S hS X.1) : (chartScheme A).Modules :=
  (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
      (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
    (chartSchemeSmallEtaleModule B S hS X M A)

/-- The presheaf that `AlgebraicGeometry.Space.restrictToChart` sheafifies is the presheaf of
`AlgebraicGeometry.Space.chartRestrictionSheaf`. -/
theorem chartRestrictionSheaf_val (M : Modules.{u, u} B S hS X.1 X.2)
    (A : SmallEtale B S hS X.1) :
    (chartRestrictionSheaf B S hS X M A).val = chartRestrictionPresheaf B S hS X.2 M A :=
  rfl

/-- The restriction of an $𝒪_X$-module to an étale chart is isomorphic to
`AlgebraicGeometry.Space.chartRestrictionSheaf`. -/
noncomputable def restrictToChartIsoChartRestrictionSheaf (M : Modules.{u, u} B S hS X.1 X.2)
    (A : SmallEtale B S hS X.1) :
    restrictToChart B S hS X.2 M A ≅ chartRestrictionSheaf B S hS X M A := by
  letI : HasSheafify (Opens.grothendieckTopology (chartScheme A)) AddCommGrpCat.{u} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, u} _ _
  letI : (Opens.grothendieckTopology (chartScheme A)).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, u} _
  refine Iso.trans (eqToIso (congrArg
    (PresheafOfModules.sheafification (J := Opens.grothendieckTopology (chartScheme A))
      (𝟙 (chartScheme A).ringCatSheaf.obj)).obj
    (chartRestrictionSheaf_val B S hS X M A).symm)) (@asIso _ _ _ _
      (DCAG.SheafOfModules.EpiMono.counitApp (chartRestrictionSheaf B S hS X M A))
      (DCAG.SheafOfModules.EpiMono.isIsoCounitApp _))

/-! ### The sections -/

/-- The inclusion of an open of the scheme of an étale chart, as a morphism of étale charts. -/
noncomputable def chartOpensHom (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) :
    (chartOpens B S hS A).obj V ⟶ A :=
  ObjectProperty.homMk (CostructuredArrow.homMk (chartOpenOverι B S hS A V) rfl)

/-- The inclusion of the open `⊤` of the scheme of an étale chart, as a morphism of étale charts. -/
noncomputable def chartOpensTopHom (A : SmallEtale B S hS X.1) :
    (chartOpens B S hS A).obj ⊤ ⟶ A :=
  chartOpensHom B S hS X A ⊤

/-- The étale chart given by the open `⊤` of the scheme of an étale chart, as an object over that
chart. -/
noncomputable abbrev chartOverOfTop (A : SmallEtale B S hS X.1) : Over A :=
  (SmallEtale.chartLocalizationEquivalence B S hS X.1 A).functor.obj
    ((representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A)).inverse.obj
      (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property ⊤))

/-- The isomorphism `AlgebraicGeometry.Space.openChartOfComparisonTopIso` is the inclusion of the
open `⊤`. -/
theorem openChartOfComparisonTopIso_hom (A : SmallEtale B S hS X.1) :
    (openChartOfComparisonTopIso B S hS X A).hom = chartOpensTopHom B S hS X A :=
  congrArg (Over.forget A).map
    (Over.mkIdTerminal.hom_ext _
      (Over.homMk (U := chartOverOfTop B S hS X A) (V := Over.mk (𝟙 A))
        (chartOpensTopHom B S hS X A) (Category.comp_id _)))

/-- The inclusion of the open `⊤` is an isomorphism of étale charts. -/
instance isIso_chartOpensTopHom (A : SmallEtale B S hS X.1) :
    IsIso (chartOpensTopHom B S hS X A) := by
  rw [← openChartOfComparisonTopIso_hom B S hS X A]
  exact Iso.isIso_hom _

/-- The sections of an $𝒪_X$-module over an étale chart are a module over the global functions on
the scheme of the chart. -/
instance moduleChartSections (M : Modules.{u, u} B S hS X.1 X.2) (A : SmallEtale B S hS X.1) :
    Module Γ(chartScheme A, ⊤) (M.val.obj (op A)) :=
  (M.val.obj (op A)).isModule

/-- The sections of an $𝒪_X$-module over an étale chart are the global sections of its restriction,
linearly over the global functions on the scheme of the chart. -/
noncomputable def chartRestrictionSheafTopEquiv (M : Modules.{u, u} B S hS X.1 X.2)
    (A : SmallEtale B S hS X.1) :
    (M.val.obj (op A) : Type u) ≃ₗ[Γ(chartScheme A, ⊤)]
      (Γ(chartRestrictionSheaf B S hS X M A, ⊤) : Type u) :=
  { (M.val.presheaf.mapIso
        (asIso (chartOpensTopHom B S hS X A)).op).addCommGroupIsoToAddEquiv.trans
      AddEquiv.ulift.symm with
    map_smul' := fun c m ↦
      congrArg ULift.up (M.val.map_smul (chartOpensTopHom B S hS X A).op c m) }

/-! ### Quasi-coherence -/

/-- The restriction of a quasi-coherent $𝒪_X$-module to the small étale site of the scheme of an
étale chart is quasi-coherent. -/
theorem isQuasicoherentOnSite_chartSchemeSmallEtaleModule (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) :
    (chartSchemeSmallEtaleModule B S hS X M A).IsQuasicoherentOnSite := by
  have hlift : (SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u} M).IsQuasicoherentOnSite :=
    SheafOfModules.IsQuasicoherentOnSite.of_iso
      (SheafOfModules.uliftForPresentationSelfIso.{u + 1, u, u, u, u} M).symm hM
  exact (isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS
    (chartFppfObject B S hS X A) (chartSchemeSmallEtaleModule B S hS X M A)).1
    (SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((representedSmallEtaleModuleEquivalence B S hS
        (chartFppfObject B S hS X A)).counitIso.app _).symm
      (isQuasicoherentOnSite_chartSmallEtaleRestriction B S hS X _ hlift A))

/-- For a quasi-coherent $𝒪_X$-module, `AlgebraicGeometry.Space.chartRestrictionSheaf` is
quasi-coherent. -/
theorem isQuasicoherent_chartRestrictionSheaf (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) :
    SheafOfModules.IsQuasicoherent (chartRestrictionSheaf B S hS X M A) :=
  _root_.AlgebraicGeometry.SmallEtale.isQuasicoherent_restrictModule
    (associatedBigEtaleSite B) (chartScheme A) (chartFppfObject B S hS X A).left.property
    (chartSchemeSmallEtaleModule B S hS X M A)
    (isQuasicoherentOnSite_chartSchemeSmallEtaleModule B S hS X M hM A)

/-- The restriction of a quasi-coherent $𝒪_X$-module to an étale chart is quasi-coherent. -/
theorem isQuasicoherent_restrictToChart (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) :
    SheafOfModules.IsQuasicoherent (restrictToChart B S hS X.2 M A) :=
  (SheafOfModules.isQuasicoherent (chartScheme A).ringCatSheaf).prop_of_iso
    (restrictToChartIsoChartRestrictionSheaf B S hS X M A).symm
    (isQuasicoherent_chartRestrictionSheaf B S hS X M hM A)

end AlgebraicGeometry.Space

end
