/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleBaseChangeMapUnitSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleEtaleBaseChangeUnitSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingModulesFlatBaseChange
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The unit square of the base change map of modules on algebraic spaces

For a commutative square `i ≫ f = f' ≫ g` of algebraic spaces, the base change map
`AlgebraicGeometry.Space.moduleBaseChangeMap` is the mate of the comparison of the two composite
direct images.

## Main results

* `AlgebraicGeometry.Space.unit_comp_modulePushforward_map_moduleBaseChangeMap`: the direct image
  along `f` of the unit along `i`, followed by the comparison of the two composite direct images, is
  the unit along `g` followed by the direct image along `g` of the base change map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X X' Y Y' : AlgebraicSpaces B S hS} (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- `CategoryTheory.unit_mateEquiv_symm` for a natural transformation between the two composites of
right adjoints, in terms of components. -/
private theorem unit_mate_of_natTrans {A₁ A₂ A₃ A₄ : Type*}
    [Category A₁] [Category A₂] [Category A₃] [Category A₄]
    {L₁ : A₁ ⥤ A₂} {R₁ : A₂ ⥤ A₁} {L₂ : A₃ ⥤ A₄} {R₂ : A₄ ⥤ A₃}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) {G : A₁ ⥤ A₃} {H : A₂ ⥤ A₄}
    (ρ : R₁ ⋙ G ⟶ H ⋙ R₂) (c : A₁) :
    G.map (adj₁.unit.app c) ≫ ρ.app (L₁.obj c) =
      adj₂.unit.app (G.obj c) ≫
        R₂.map (((mateEquiv adj₁ adj₂).symm (TwoSquare.mk R₁ H G R₂ ρ)).app c) :=
  unit_mateEquiv_symm adj₁ adj₂ (TwoSquare.mk R₁ H G R₂ ρ) c

/-- For a commutative square `i ≫ f = f' ≫ g`, the direct image along `f` of the unit `K ⟶ i_*i^*K`
followed by the comparison `f_*i_*i^*K ⟶ g_*f'_*i^*K` is the unit of `f_*K` along `g` followed by
the direct image along `g` of the base change map. -/
theorem unit_comp_modulePushforward_map_moduleBaseChangeMap (comm : i ≫ f = f' ≫ g)
    (K : Modules.{u, u} B S hS X.1 X.2) :
    (modulePushforward B S hS f).map ((modulePullbackAdjunction B S hS i).unit.app K) ≫
        (modulePushforwardSquareComparison B S hS i f' f g comm).app
          ((modulePullback B S hS i).obj K) =
      (modulePullbackAdjunction B S hS g).unit.app ((modulePushforward B S hS f).obj K) ≫
        (modulePushforward B S hS g).map ((moduleBaseChangeMap f g f' i comm).app K) := by
  have e : moduleBaseChangeMap f g f' i comm =
      (mateEquiv (modulePullbackAdjunction B S hS i)
          (modulePullbackAdjunction B S hS g)).symm
        (TwoSquare.mk (modulePushforward B S hS i) (modulePushforward B S hS f')
          (modulePushforward B S hS f) (modulePushforward B S hS g)
          (modulePushforwardSquareComparison B S hS i f' f g comm)) := rfl
  rw [e]
  exact unit_mate_of_natTrans (modulePullbackAdjunction B S hS i)
    (modulePullbackAdjunction B S hS g)
    (modulePushforwardSquareComparison B S hS i f' f g comm) K

end AlgebraicGeometry.Space
