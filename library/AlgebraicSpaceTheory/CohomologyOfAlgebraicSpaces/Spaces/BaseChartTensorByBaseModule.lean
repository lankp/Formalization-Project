/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BaseChartTensorByBaseModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsTerminalChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import Preliminaries.ModulesOnSites.Sheaf.TensorByBaseModule

/-!
# The tensor product of a module with a module over the ring of an affine base

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.TensorByBaseModule

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- The ring of functions on the chart `V₀` of `Y`. -/
abbrev baseChartRing (Y : AlgebraicSpaces B S hS) (V₀ : SmallEtale B S hS Y.1) : Type u :=
  Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V₀), ⊤)

/-- The homomorphism `A ⟶ 𝒪_X(U)` of a morphism `f : X ⟶ Y`, for the ring `A` of a terminal chart of
`Y`. -/
def baseChartRingHom (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1} (hV₀ : IsTerminal V₀)
    (U : (SmallEtale B S hS X.1)ᵒᵖ) :
    baseChartRing B S hS Y V₀ →+* (structureSheaf B S hS X.1 X.2).obj.obj U :=
  (globalFunctionsChartRestriction B S hS X U.unop).comp
    ((globalSectionsRingHomSite B S hS f).comp
      (globalSectionsChartRingEquiv B S hS Y hV₀).symm.toRingHom)

/-- The morphism from the constant presheaf `A` to `𝒪_X` of a morphism `f : X ⟶ Y`, for the ring `A`
of a terminal chart of `Y`. -/
def baseChartCoefficientMap (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1} (hV₀ : IsTerminal V₀) :
    constantRingPresheaf (C := SmallEtale B S hS X.1) (baseChartRing B S hS Y V₀) ⟶
      (structureSheaf B S hS X.1 X.2).obj where
  app U := CommRingCat.ofHom (baseChartRingHom B S hS f hV₀ U)
  naturality {U W} g := by
    refine (Category.id_comp _).trans (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_))
    change globalFunctionsChartRestriction B S hS X W.unop
        ((globalSectionsRingHomSite B S hS f)
          ((globalSectionsChartRingEquiv B S hS Y hV₀).symm a))
      = (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS X.1).map g.unop)))).hom
            (globalFunctionsChartRestriction B S hS X U.unop
              ((globalSectionsRingHomSite B S hS f)
                ((globalSectionsChartRingEquiv B S hS Y hV₀).symm a)))
    exact (congrFun (globalFunctionsChartRestriction_naturality B S hS X g.unop) _).symm

/-- Over a chart `U`, the morphism `baseChartCoefficientMap` is `baseChartRingHom`. -/
@[simp]
theorem baseChartCoefficientMap_app (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1}
    (hV₀ : IsTerminal V₀) (U : (SmallEtale B S hS X.1)ᵒᵖ) :
    (baseChartCoefficientMap B S hS f hV₀).app U =
      CommRingCat.ofHom (baseChartRingHom B S hS f hV₀ U) :=
  rfl

/-- The functor `M ↦ 𝓕 ⊗_A M` from `A`-modules to modules on `X`, for the ring `A` of a terminal
chart of `Y`. -/
def tensorByBaseChartModule (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1} (hV₀ : IsTerminal V₀)
    (𝓕 : Modules.{u, u} B S hS X.1 X.2) :
    ModuleCat.{u} (baseChartRing B S hS Y V₀) ⥤ Modules.{u, u} B S hS X.1 X.2 :=
  tensorByBaseModuleOfHom _ (SmallEtale.topology B S hS X.1)
    (structureSheaf B S hS X.1 X.2) 𝓕 (baseChartCoefficientMap B S hS f hV₀)

/-- The functor `𝓕 ⊗_A -` is additive. -/
instance additive_tensorByBaseChartModule (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1}
    (hV₀ : IsTerminal V₀) (𝓕 : Modules.{u, u} B S hS X.1 X.2) :
    (tensorByBaseChartModule B S hS f hV₀ 𝓕).Additive :=
  tensorByBaseModuleOfHom_additive _ (SmallEtale.topology B S hS X.1)
    (structureSheaf B S hS X.1 X.2) 𝓕 (baseChartCoefficientMap B S hS f hV₀)

/-- The functor `𝓕 ⊗_A -` preserves small colimits. -/
instance preservesColimitsOfSize_tensorByBaseChartModule (f : X ⟶ Y)
    {V₀ : SmallEtale B S hS Y.1} (hV₀ : IsTerminal V₀) (𝓕 : Modules.{u, u} B S hS X.1 X.2) :
    PreservesColimitsOfSize.{u, u} (tensorByBaseChartModule B S hS f hV₀ 𝓕) :=
  preservesColimitsOfSize_tensorByBaseModuleOfHom _ (SmallEtale.topology B S hS X.1)
    (structureSheaf B S hS X.1 X.2) 𝓕 (baseChartCoefficientMap B S hS f hV₀)

/-- The isomorphism `𝓕 ⊗_A A ≅ 𝓕`. -/
def tensorByBaseChartModuleUnitIso (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1}
    (hV₀ : IsTerminal V₀) (𝓕 : Modules.{u, u} B S hS X.1 X.2) :
    (tensorByBaseChartModule B S hS f hV₀ 𝓕).obj
        (ModuleCat.of _ (baseChartRing B S hS Y V₀)) ≅ 𝓕 :=
  tensorByBaseModuleOfHomUnitIso _ (SmallEtale.topology B S hS X.1)
    (structureSheaf B S hS X.1 X.2) 𝓕 (baseChartCoefficientMap B S hS f hV₀)

end AlgebraicGeometry.Space
