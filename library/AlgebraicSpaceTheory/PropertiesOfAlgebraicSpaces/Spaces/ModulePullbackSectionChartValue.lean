/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePullbackSectionChartValue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafPullbackUnitSections
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences

/-!
# The pullback of a section on a chart

Let $f : X → Y$ be a morphism of algebraic spaces, `d` a diagram with an étale chart `d.U` of $X$
over an étale chart `d.V` of $Y$, and $M$ an $𝒪_Y$-module. A section of $M$ over `d.V` has a
pullback, a section of $f^*M$ over `d.U`. The isomorphism $𝒪_X ≅ f^*𝒪_Y$ sends $1$ to the pullback
of $1$.

## Main definitions

* `AlgebraicGeometry.Space.modulePullbackChartSection`: the pullback of a section over a chart.

## Main results

* `AlgebraicGeometry.Space.modulePullbackChartSection_map`: the pullback of sections is natural in
  the module.
* `AlgebraicGeometry.Space.modulePullbackUnitIso_inv_val_app_one`: $𝒪_X ≅ f^*𝒪_Y$ sends $1$ to the
  pullback of $1$.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 07SI](https://stacks.math.columbia.edu/tag/07SI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.RingedToposModules

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (M : Modules.{u, u} B S hS Y.1 Y.2)

/-- An isomorphism of modules is injective on sections. -/
private theorem iso_val_app_injective {Z : AlgebraicSpaces B S hS}
    {M₁ M₂ : Modules.{u, u} B S hS Z.1 Z.2} (e : M₁ ≅ M₂)
    (W : (SmallEtale B S hS Z.1)ᵒᵖ) {x y : M₁.val.obj W}
    (h : e.hom.val.app W x = e.hom.val.app W y) : x = y := by
  have hx : ∀ z : M₁.val.obj W, e.inv.val.app W (e.hom.val.app W z) = z := fun z ↦
    (SheafOfModules.comp_val_app_apply e.hom e.inv W z).symm.trans
      (congrArg (fun m : M₁ ⟶ M₁ ↦ m.val.app W z) e.hom_inv_id)
  exact ((hx x).symm.trans (congrArg (fun z ↦ e.inv.val.app W z) h)).trans (hx y)

/-! ### The pullback of a section -/

/-- The projection of $f_*A$ to a chart commutes with a morphism $A₁ → A₂$ of $𝒪_X$-modules. -/
private theorem chartProjection_pushforward_map_apply {A₁ A₂ : Modules.{u, u} B S hS X.1 X.2}
    (ψ : A₁ ⟶ A₂) (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (t : ((pushforwardModules (smallEtaleRingedToposModulesHom B S hS f)).obj A₁).val.obj
      (op d.V)) :
    (moduleChartProjection B S hS f d.V (indexOfChartDiagram B S hS f d)).app
        (moduleSetSheaf B S hS X A₂)
      (((pushforwardModules (smallEtaleRingedToposModulesHom B S hS f)).map ψ).val.app
        (op d.V) t)
      = ψ.val.app (op d.U)
        ((moduleChartProjection B S hS f d.V (indexOfChartDiagram B S hS f d)).app
          (moduleSetSheaf B S hS X A₁) t) :=
  (Functor.natTrans_app_map_apply
    (moduleChartProjection B S hS f d.V (indexOfChartDiagram B S hS f d))
    ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).map ψ) t)

/-- The pullback of a section `s` of $M$ over the chart `d.V` of $Y$ to the chart `d.U` of $X$: the
value at `s` of the unit $M → f_*f^*M$, projected to `d.U`. -/
noncomputable def modulePullbackChartSection (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (s : M.val.obj (op d.V)) : ((modulePullback B S hS f).obj M).val.obj (op d.U) :=
  (moduleChartProjection B S hS f d.V (indexOfChartDiagram B S hS f d)).app
      (moduleSetSheaf B S hS X ((modulePullback B S hS f).obj M))
    (((pullbackAdjPushforwardModules
        (smallEtaleRingedToposModulesHom B S hS f)).unit.app M).val.app (op d.V) s)

variable {M' : Modules.{u, u} B S hS Y.1 Y.2}

/-- The pullback of sections is natural in the module. -/
theorem modulePullbackChartSection_map (a : M ⟶ M')
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) (s : M.val.obj (op d.V)) :
    ((modulePullback B S hS f).map a).val.app (op d.U)
        (modulePullbackChartSection B S hS f M d s)
      = modulePullbackChartSection B S hS f M' d (a.val.app (op d.V) s) := by
  have hnat : a ≫ (pullbackAdjPushforwardModules
        (smallEtaleRingedToposModulesHom B S hS f)).unit.app M'
      = (pullbackAdjPushforwardModules
            (smallEtaleRingedToposModulesHom B S hS f)).unit.app M ≫
        (pushforwardModules (smallEtaleRingedToposModulesHom B S hS f)).map
          ((modulePullback B S hS f).map a) :=
    (pullbackAdjPushforwardModules
      (smallEtaleRingedToposModulesHom B S hS f)).unit.naturality a
  have hx := congrArg
    (fun m : M ⟶ (pushforwardModules (smallEtaleRingedToposModulesHom B S hS f)).obj
        ((modulePullback B S hS f).obj M') ↦ m.val.app (op d.V) s) hnat
  refine (chartProjection_pushforward_map_apply B S hS f _ d _).symm.trans ?_
  exact congrArg
    ((moduleChartProjection B S hS f d.V (indexOfChartDiagram B S hS f d)).app
      (moduleSetSheaf B S hS X ((modulePullback B S hS f).obj M'))) hx.symm

/-! ### The structure sheaf -/

/-- The morphism $𝒪_Y → f_*𝒪_X$ adjoint to $f^*𝒪_Y ≅ 𝒪_X$, on the section $1$. -/
private theorem unit_comp_pushforward_modulePullbackUnitIso_apply_one
    (W : (SmallEtale B S hS Y.1)ᵒᵖ) :
    ((pullbackAdjPushforwardModules
            (smallEtaleRingedToposModulesHom B S hS f)).unit.app
          (SheafOfModules.unit (structureRingSheaf B S hS Y)) ≫
        (pushforwardModules (smallEtaleRingedToposModulesHom B S hS f)).map
          (modulePullbackUnitIso B S hS f).hom).val.app W
        (1 : (structureRingSheaf B S hS Y).obj.obj W)
      = ((smallEtaleRingedToposModulesHom B S hS f).toToposHom.pushforward.map
            (unitTerminalHomEquiv (structureRingSheaf B S hS X)
              (SheafOfModules.unit (structureRingSheaf B S hS X)) (𝟙 _))).hom.app W
          ((MorphismOfTopoi.pushforwardTerminalSection
              (smallEtaleRingedToposModulesHom B S hS f).toToposHom).hom.app W
            (terminalSheafSection (SmallEtale.topology B S hS Y.1) W)) :=
  (congrArg
    (fun m : SheafOfModules.unit (structureRingSheaf B S hS Y) ⟶
        (pushforwardModules (smallEtaleRingedToposModulesHom B S hS f)).obj
          (SheafOfModules.unit (structureRingSheaf B S hS X)) ↦
      m.val.app W (1 : (structureRingSheaf B S hS Y).obj.obj W))
    (Adjunction.homEquiv_unit
      (pullbackAdjPushforwardModules (smallEtaleRingedToposModulesHom B S hS f))
      (SheafOfModules.unit (structureRingSheaf B S hS Y))
      (SheafOfModules.unit (structureRingSheaf B S hS X))
      (modulePullbackUnitIso B S hS f).hom)).symm.trans
    (pullbackModulesObjUnitIso_inv_adjunct_val_app_one
      (smallEtaleRingedToposModulesHom B S hS f) W)

/-- The isomorphism $f^*𝒪_Y ≅ 𝒪_X$ sends the pullback of $1$ to $1$. -/
theorem modulePullbackUnitIso_hom_val_app_modulePullbackChartSection
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    (modulePullbackUnitIso B S hS f).hom.val.app (op d.U)
        (modulePullbackChartSection B S hS f
          (SheafOfModules.unit (structureRingSheaf B S hS Y)) d
          (1 : (structureRingSheaf B S hS Y).obj.obj (op d.V)))
      = (1 : (structureRingSheaf B S hS X).obj.obj (op d.U)) := by
  refine (chartProjection_pushforward_map_apply B S hS f _ d _).symm.trans ?_
  refine Eq.trans (congrArg
    ((moduleChartProjection B S hS f d.V (indexOfChartDiagram B S hS f d)).app
      (moduleSetSheaf B S hS X (SheafOfModules.unit (structureRingSheaf B S hS X))))
    (unit_comp_pushforward_modulePullbackUnitIso_apply_one B S hS f (op d.V))) ?_
  exact (Functor.natTrans_app_map_apply
      (moduleChartProjection B S hS f d.V (indexOfChartDiagram B S hS f d))
      (unitTerminalHomEquiv (structureRingSheaf B S hS X)
        (SheafOfModules.unit (structureRingSheaf B S hS X)) (𝟙 _)) _).trans
    (unitTerminalHomEquiv_id_app_apply (structureRingSheaf B S hS X) _ _)

/-- The isomorphism $𝒪_X ≅ f^*𝒪_Y$ sends $1$ to the pullback of $1$. -/
theorem modulePullbackUnitIso_inv_val_app_one (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    (modulePullbackUnitIso B S hS f).inv.val.app (op d.U)
        (1 : (structureRingSheaf B S hS X).obj.obj (op d.U))
      = modulePullbackChartSection B S hS f
          (SheafOfModules.unit (structureRingSheaf B S hS Y)) d
          (1 : (structureRingSheaf B S hS Y).obj.obj (op d.V)) := by
  refine iso_val_app_injective B S hS (modulePullbackUnitIso B S hS f) (op d.U)
    (Eq.trans ?_ (modulePullbackUnitIso_hom_val_app_modulePullbackChartSection
      B S hS f d).symm)
  exact (SheafOfModules.comp_val_app_apply (modulePullbackUnitIso B S hS f).inv
      (modulePullbackUnitIso B S hS f).hom (op d.U) _).symm.trans
    (congrArg
      (fun m : SheafOfModules.unit (structureRingSheaf B S hS X) ⟶
          SheafOfModules.unit (structureRingSheaf B S hS X) ↦
        m.val.app (op d.U) (1 : (structureRingSheaf B S hS X).obj.obj (op d.U)))
      (modulePullbackUnitIso B S hS f).inv_hom_id)

end AlgebraicGeometry.Space

end
