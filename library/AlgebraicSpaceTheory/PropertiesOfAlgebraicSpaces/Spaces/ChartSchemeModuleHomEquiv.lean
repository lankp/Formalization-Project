/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSchemeModuleHomEquiv.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleFunctorial

/-!
# Morphisms between restrictions of quasi-coherent modules to an étale chart

Let $M$ and $N$ be quasi-coherent $𝒪_X$-modules and $A$ an étale chart of $X$ with scheme $T$. The
morphisms $M|_A → N|_A$ on the localization of the small étale site at $A$ correspond to the
morphisms between the quasi-coherent modules on $T$ given by $M$ and $N$.

## Main definitions

* `AlgebraicGeometry.Space.chartModuleReindexEquivalence`: modules on the localization at a chart
  are modules on the small étale site of the chart.
* `AlgebraicGeometry.Space.chartSchemeModuleHomEquiv`: the bijection above.

## Main results

* `AlgebraicGeometry.Space.chartSchemeModuleHomEquiv_restrictionFunctor_map`: on restrictions of a
  morphism $M → N$, the bijection is the restriction functor to $T$.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### Modules on the localization at a chart -/

/-- The equivalence between the modules on the localization of the small étale site of $X$ at an
étale chart and the modules on the small étale site of the chart (Tag 04M0). -/
noncomputable def chartModuleReindexEquivalence (A : SmallEtale B S hS X.1) :
    SheafOfModules.{u} ((structureRingSheaf B S hS X).over A) ≌
      SheafOfModules.{u} (chartStructureRingSheaf B S hS X A) :=
  @DCAG.SheafOfModules.reindexEquivalence _ _ _ _
    ((SmallEtale.topology B S hS X.1).over A)
    (SmallEtale.topology B S hS (chartSpace B S hS X A).1)
    (SmallEtale.chartLocalizationEquivalence B S hS X.1 A)
    (isContinuous_chartLocalization_chartSpace B S hS X A)
    inferInstance
    ((structureRingSheaf B S hS X).over A)

/-! ### The steps of the bijection -/

/-- The morphisms between the restrictions of `M` and `N` to the localization at an étale chart
correspond to those between the restrictions to the small étale site of the chart. -/
noncomputable def chartSmallEtaleRestrictionHomEquiv
    (M N : SheafOfModules.{u} (structureRingSheaf B S hS X)) (A : SmallEtale B S hS X.1) :
    (M.over A ⟶ N.over A) ≃
      (chartSmallEtaleRestriction B S hS X M A ⟶ chartSmallEtaleRestriction B S hS X N A) :=
  (chartModuleReindexEquivalence B S hS X A).fullyFaithfulFunctor.homEquiv

/-- The morphisms between the restrictions of `M` and `N` to the small étale site of a chart are the
same in the category of quasi-coherent modules and in that of all modules. -/
noncomputable def chartSmallEtaleQcohHomEquiv
    (M N : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    (chartSmallEtaleQcoh B S hS X M hM A ⟶ chartSmallEtaleQcoh B S hS X N hN A) ≃
      (chartSmallEtaleRestriction B S hS X M A ⟶ chartSmallEtaleRestriction B S hS X N A) :=
  (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    (chartStructureRingSheaf B S hS X A)).fullyFaithfulι.homEquiv

/-- The morphisms between the quasi-coherent restrictions of `M` and `N` to the small étale site of
a chart correspond to those between the quasi-coherent modules on the scheme of the chart (Tags 03DX
(2) and 03ED). -/
noncomputable def chartSchemeQcohHomEquiv
    (M N : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    (chartSmallEtaleQcoh B S hS X M hM A ⟶ chartSmallEtaleQcoh B S hS X N hN A) ≃
      (chartSchemeQcoh B S hS X M hM A ⟶ chartSchemeQcoh B S hS X N hN A) :=
  (representedQuasicoherentSchemeEquivalence B S hS
    ((SmallEtale.toOver B S hS X.1).obj A)).fullyFaithfulInverse.homEquiv

/-- The morphisms between the restrictions of `M` and `N` to the scheme of a chart are the same in
the category of quasi-coherent modules and in that of all modules. -/
noncomputable def chartSchemeModuleObjHomEquiv
    (M N : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    (chartSchemeQcoh B S hS X M hM A ⟶ chartSchemeQcoh B S hS X N hN A) ≃
      (chartSchemeModule B S hS X M hM A ⟶ chartSchemeModule B S hS X N hN A) :=
  (SheafOfModules.isQuasicoherent (chartScheme A).ringCatSheaf).fullyFaithfulι.homEquiv

/-! ### The bijection -/

/-- For quasi-coherent $𝒪_X$-modules `M` and `N` and an étale chart `A`, the morphisms $M|_A → N|_A$
on the localization at `A` correspond to the morphisms between the restrictions of `M` and `N` to
the scheme of `A`. -/
noncomputable def chartSchemeModuleHomEquiv
    (M N : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    (M.over A ⟶ N.over A) ≃
      (chartSchemeModule B S hS X M hM A ⟶ chartSchemeModule B S hS X N hN A) :=
  ((chartSmallEtaleRestrictionHomEquiv B S hS X M N A).trans
      (chartSmallEtaleQcohHomEquiv B S hS X M N hM hN A).symm).trans
    ((chartSchemeQcohHomEquiv B S hS X M N hM hN A).trans
      (chartSchemeModuleObjHomEquiv B S hS X M N hM hN A))

/-- On the restriction of a morphism $M → N$, the bijection
`AlgebraicGeometry.Space.chartSchemeModuleHomEquiv` is
`AlgebraicGeometry.Space.chartSchemeModuleFunctor`. -/
theorem chartSchemeModuleHomEquiv_restrictionFunctor_map (A : SmallEtale B S hS X.1)
    {M N : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (φ : M ⟶ N) :
    chartSchemeModuleHomEquiv B S hS X M.obj N.obj M.property N.property A
        ((SheafOfModules.overFunctor (structureRingSheaf B S hS X) A).map φ.hom) =
      (chartSchemeModuleFunctor B S hS X A).map φ := rfl

end AlgebraicGeometry.Space

end
