/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSchemeModuleHomEquivComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleHomEquiv

/-!
# `chartSchemeModuleHomEquiv` is compatible with composition

## Main results

* `chartSchemeModuleHomEquiv_comp`: it carries composites to composites.
* `chartSchemeModuleHomEquiv_overFunctor_map_comp`: it is natural in the source.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DX, 03ED, 07UM
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    (M L N : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (hL : L.IsQuasicoherentOnSite)
    (hN : N.IsQuasicoherentOnSite)

/-! ### The four factors -/

/-- The equivalence `chartSmallEtaleRestrictionHomEquiv` carries composites to composites. -/
theorem chartSmallEtaleRestrictionHomEquiv_comp (A : SmallEtale B S hS X.1)
    (u : M.over A ⟶ L.over A) (α : L.over A ⟶ N.over A) :
    chartSmallEtaleRestrictionHomEquiv B S hS X M N A (u ≫ α) =
      chartSmallEtaleRestrictionHomEquiv B S hS X M L A u ≫
        chartSmallEtaleRestrictionHomEquiv B S hS X L N A α :=
  (chartModuleReindexEquivalence B S hS X A).functor.map_comp u α

/-- The inverse of `chartSmallEtaleQcohHomEquiv` carries composites to composites. -/
theorem chartSmallEtaleQcohHomEquiv_symm_comp (A : SmallEtale B S hS X.1)
    (a : chartSmallEtaleRestriction B S hS X M A ⟶ chartSmallEtaleRestriction B S hS X L A)
    (b : chartSmallEtaleRestriction B S hS X L A ⟶ chartSmallEtaleRestriction B S hS X N A) :
    (chartSmallEtaleQcohHomEquiv B S hS X M N hM hN A).symm (a ≫ b) =
      (chartSmallEtaleQcohHomEquiv B S hS X M L hM hL A).symm a ≫
        (chartSmallEtaleQcohHomEquiv B S hS X L N hL hN A).symm b :=
  (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    (chartStructureRingSheaf B S hS X A)).fullyFaithfulι.preimage_comp
      (X := chartSmallEtaleQcoh B S hS X M hM A) (Y := chartSmallEtaleQcoh B S hS X L hL A)
      (Z := chartSmallEtaleQcoh B S hS X N hN A) a b

/-- The equivalence `chartSchemeQcohHomEquiv` carries composites to composites. -/
theorem chartSchemeQcohHomEquiv_comp (A : SmallEtale B S hS X.1)
    (a : chartSmallEtaleQcoh B S hS X M hM A ⟶ chartSmallEtaleQcoh B S hS X L hL A)
    (b : chartSmallEtaleQcoh B S hS X L hL A ⟶ chartSmallEtaleQcoh B S hS X N hN A) :
    chartSchemeQcohHomEquiv B S hS X M N hM hN A (a ≫ b) =
      chartSchemeQcohHomEquiv B S hS X M L hM hL A a ≫
        chartSchemeQcohHomEquiv B S hS X L N hL hN A b :=
  (representedQuasicoherentSchemeEquivalence B S hS
    ((SmallEtale.toOver B S hS X.1).obj A)).inverse.map_comp a b

/-- The equivalence `chartSchemeModuleObjHomEquiv` carries composites to composites. -/
theorem chartSchemeModuleObjHomEquiv_comp (A : SmallEtale B S hS X.1)
    (a : chartSchemeQcoh B S hS X M hM A ⟶ chartSchemeQcoh B S hS X L hL A)
    (b : chartSchemeQcoh B S hS X L hL A ⟶ chartSchemeQcoh B S hS X N hN A) :
    chartSchemeModuleObjHomEquiv B S hS X M N hM hN A (a ≫ b) =
      chartSchemeModuleObjHomEquiv B S hS X M L hM hL A a ≫
        chartSchemeModuleObjHomEquiv B S hS X L N hL hN A b :=
  (SheafOfModules.isQuasicoherent (chartScheme A).ringCatSheaf).ι.map_comp a b

/-! ### The equivalence -/

/-- The equivalence `chartSchemeModuleHomEquiv` carries composites to composites. -/
theorem chartSchemeModuleHomEquiv_comp (A : SmallEtale B S hS X.1)
    (u : M.over A ⟶ L.over A) (α : L.over A ⟶ N.over A) :
    chartSchemeModuleHomEquiv B S hS X M N hM hN A (u ≫ α) =
      chartSchemeModuleHomEquiv B S hS X M L hM hL A u ≫
        chartSchemeModuleHomEquiv B S hS X L N hL hN A α :=
  (congrArg (fun z : chartSmallEtaleRestriction B S hS X M A ⟶
          chartSmallEtaleRestriction B S hS X N A =>
        chartSchemeModuleObjHomEquiv B S hS X M N hM hN A
          (chartSchemeQcohHomEquiv B S hS X M N hM hN A
            ((chartSmallEtaleQcohHomEquiv B S hS X M N hM hN A).symm z)))
      (chartSmallEtaleRestrictionHomEquiv_comp B S hS X M L N A u α)).trans
    ((congrArg (fun z : chartSmallEtaleQcoh B S hS X M hM A ⟶
            chartSmallEtaleQcoh B S hS X N hN A =>
          chartSchemeModuleObjHomEquiv B S hS X M N hM hN A
            (chartSchemeQcohHomEquiv B S hS X M N hM hN A z))
        (chartSmallEtaleQcohHomEquiv_symm_comp B S hS X M L N hM hL hN A _ _)).trans
      ((congrArg (fun z : chartSchemeQcoh B S hS X M hM A ⟶ chartSchemeQcoh B S hS X N hN A ↦
            chartSchemeModuleObjHomEquiv B S hS X M N hM hN A z)
          (chartSchemeQcohHomEquiv_comp B S hS X M L N hM hL hN A _ _)).trans
        (chartSchemeModuleObjHomEquiv_comp B S hS X M L N hM hL hN A _ _)))

/-- The equivalence `chartSchemeModuleHomEquiv` is natural in the source, for morphisms of
quasi-coherent `𝒪_X`-modules. -/
theorem chartSchemeModuleHomEquiv_overFunctor_map_comp (A : SmallEtale B S hS X.1)
    {M' L' : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (u : M' ⟶ L')
    (α : L'.obj.over A ⟶ N.over A) :
    chartSchemeModuleHomEquiv B S hS X M'.obj N M'.property hN A
        ((SheafOfModules.overFunctor (structureRingSheaf B S hS X) A).map u.hom ≫ α) =
      (chartSchemeModuleFunctor B S hS X A).map u ≫
        chartSchemeModuleHomEquiv B S hS X L'.obj N L'.property hN A α :=
  (chartSchemeModuleHomEquiv_comp B S hS X M'.obj L'.obj N M'.property L'.property hN A _ α).trans
    (congrArg
      (fun z : chartSchemeModule B S hS X M'.obj M'.property A ⟶
            chartSchemeModule B S hS X L'.obj L'.property A =>
        z ≫ chartSchemeModuleHomEquiv B S hS X L'.obj N L'.property hN A α)
      (chartSchemeModuleHomEquiv_restrictionFunctor_map B S hS X A u))

end AlgebraicGeometry.Space

end
