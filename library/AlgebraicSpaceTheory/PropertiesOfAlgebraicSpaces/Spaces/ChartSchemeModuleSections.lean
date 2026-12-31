/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSchemeModuleSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.Restriction

/-!
# Sections of the restriction of a quasi-coherent module to an étale chart

Let $M$ be a quasi-coherent $𝒪_X$-module and $A$ an étale chart of $X$ with scheme $T$. The
quasi-coherent module on $T$ given by $M$ is the restriction to the opens of $T$ of the restriction
of $M$ to the small étale site of $T$. So its sections over an open $V$ are those of $M$ over the
étale chart $V$.

## Main definitions

* `AlgebraicGeometry.Space.chartSchemeEtaleQcoh`, `AlgebraicGeometry.Space.chartSchemeEtaleModule`:
  the restriction of $M$ to the small étale site of $T$.

## Main results

* `AlgebraicGeometry.Space.chartSchemeModuleIsoRestrictModule`: the isomorphism above.
* `AlgebraicGeometry.Space.openChart_eq_chartLocalization_opensObj`: an open of $T$, as an object of
  the small étale site of $T$, corresponds to its étale chart of $X$.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 0GN7](https://stacks.math.columbia.edu/tag/0GN7)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### The restriction to the small étale site of the scheme of a chart -/

/-- The restriction of a quasi-coherent $𝒪_X$-module to the small étale site of the scheme of an
étale chart, as a quasi-coherent module. -/
noncomputable abbrev chartSchemeEtaleQcoh
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) :=
  (representedQuasicoherentEquivalence B S hS ((SmallEtale.toOver B S hS X.1).obj A)).inverse.obj
    (chartSmallEtaleQcoh B S hS X M hM A)

/-- The restriction of a quasi-coherent $𝒪_X$-module to the small étale site of the scheme of an
étale chart, as a sheaf of modules. -/
noncomputable abbrev chartSchemeEtaleModule
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) :=
  (chartSchemeEtaleQcoh B S hS X M hM A).obj

/-- The associated module of the restriction of a quasi-coherent $𝒪_X$-module to the scheme of an
étale chart is its restriction to the small étale site of that scheme. -/
noncomputable def associatedModuleChartSchemeModuleIso
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) :=
  (ObjectProperty.ι _).mapIso
    ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleEquivalence'
      (associatedBigEtaleSite B) (chartScheme A)
      ((SmallEtale.toOver B S hS X.1).obj A).left.property).counitIso.app
        (chartSchemeEtaleQcoh B S hS X M hM A))

/-- The restriction of a quasi-coherent $𝒪_X$-module to the scheme of an étale chart is the
restriction to the opens of the module on the small étale site of that scheme. -/
noncomputable def chartSchemeModuleIsoRestrictModule
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) :
    chartSchemeModule B S hS X M hM A ≅
      (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) ((SmallEtale.toOver B S hS X.1).obj A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A) :=
  have := _root_.AlgebraicGeometry.SmallEtale.unitIsoOnQuasicoherent
    (associatedBigEtaleSite B) (chartScheme A)
    ((SmallEtale.toOver B S hS X.1).obj A).left.property
    (chartSchemeQcoh B S hS X M hM A)
  (asIso ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction
      (associatedBigEtaleSite B) (chartScheme A)
      ((SmallEtale.toOver B S hS X.1).obj A).left.property).unit.app
        (chartSchemeQcoh B S hS X M hM A).obj)).trans
    ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
      (chartScheme A) ((SmallEtale.toOver B S hS X.1).obj A).left.property).mapIso
        (associatedModuleChartSchemeModuleIso B S hS X M hM A))

/-! ### Sections over an open -/

/-- An open of the scheme of an étale chart, as an object of the small étale site of that scheme,
corresponds to the étale chart `AlgebraicGeometry.Space.openChart` of $X$. -/
theorem openChart_eq_chartLocalization_opensObj
    (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens) :
    ((SmallEtale.chartLocalizationEquivalence B S hS X.1 A).functor.obj
        ((representedSmallEtaleEquivalence B S hS
          ((SmallEtale.toOver B S hS X.1).obj A)).inverse.obj
            (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
              (chartScheme A) ((SmallEtale.toOver B S hS X.1).obj A).left.property V))).left =
      openChart B S hS X.1 A V :=
  ObjectProperty.FullSubcategory.ext
    (congrArg (fun g ↦ CostructuredArrow.mk
        (yoneda.map (Over.homMk (V := (SmallEtale.toOver B S hS X.1).obj A)
          (U := Over.mk (g ≫ ((SmallEtale.toOver B S hS X.1).obj A).hom)) g (w := rfl)) ≫
            A.obj.hom))
      (B.inclusion.map_injective (B.inclusion.map_preimage _).symm))

end AlgebraicGeometry.Space

end
