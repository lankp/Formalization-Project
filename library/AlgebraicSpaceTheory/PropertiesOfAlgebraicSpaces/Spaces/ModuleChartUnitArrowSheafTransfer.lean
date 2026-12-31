/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleChartUnitArrowSheafTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitChain

/-!
# The unit of étale restriction on underlying sheaves of sets

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `τ : U ⟶ X` an étale morphism. The first arrow
`f_*F ⟶ (τ ≫ f)_*(F|_U)` of the exact sequence `0 → f_*F → (τ ≫ f)_*(F|_U) → (ρ ≫ f)_*(F|_R)`, for
`ρ : R = U ×_X U ⟶ X` (`AlgebraicGeometry.Space.exact_moduleChartDirectImage`), contains `f_*` of
the unit `F ⟶ τ_*(F|_U)`. This file gives its map of underlying sheaves of sets.

## Main results

* `AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePushforward_map_unit_app`

## References

* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y U : AlgebraicSpaces B S hS}

/-! ### The unit of étale restriction of sheaves of sets, in the module spelling -/

/-- The unit `F ⟶ τ_*(F|_U)` for the sheaf of sets underlying an `𝒪_X`-module `F`, as a morphism
between the sheaves of sets underlying modules. -/
def moduleSheafRestrictionUnitApp (τ : U ⟶ X) (hτ : IsEtale B S hS τ.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F ⟶
      (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj
        ((modulePushforward B S hS τ).obj
          ((etaleModulePullback.{u, u} B S hS τ hτ).obj F)) :=
  (smallEtaleSetRestrictionAdjunction B S hS τ hτ).unit.app
    ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)

/-! ### The unit factor of the first arrow -/

/-- On underlying sheaves of sets, `f_*` of the unit `F ⟶ τ_*(F|_U)` for modules is `f_*` of the
unit for sheaves of sets. -/
theorem moduleSheafFunctor_map_modulePushforward_map_unit_app (f : X ⟶ Y) {τ : U ⟶ X}
    (hτ : IsEtale B S hS τ.hom) (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        ((modulePushforward B S hS f).map
          ((etaleModulePullbackAdjunction B S hS τ hτ).unit.app F)) =
      (smallEtaleDirectImage B S hS f).map (moduleSheafRestrictionUnitApp B S hS τ hτ F) :=
  congrArg (smallEtaleDirectImage B S hS f).map
    (show _ = moduleSheafRestrictionUnitApp B S hS τ hτ F from
      moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit_app B S hS τ hτ F)

end AlgebraicGeometry.Space

end
