/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GlobalSectionsPullbackChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.RlimBasic
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsSquareComparison

/-!
# The pullback of a global section, on a chart

For a morphism `g : Y' ⟶ Y` of algebraic spaces and an `𝒪_Y`-module `M`, a global section `s` of `M`
pulls back to a global section of `g^*M`: the image of `s` under the unit `M ⟶ g_*g^*M` (Stacks
03LU)
and the identification of the global sections of `g_*g^*M` with those of `g^*M` (Stacks 0732).

## Main results

* `AlgebraicGeometry.Space.pushforwardTerminalHomEquiv_hom_app_chart`: the comparison of the global
  sections of a direct image is, on a chart, the chart projection of the direct image.
* `AlgebraicGeometry.Space.modulePullbackGlobalSection_val_chartDiagram`: the pullback of a global
  section is, on a chart diagram, the chart section of its value.

## References

* [Stacks Project, Tag 0732](https://stacks.math.columbia.edu/tag/0732)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Cohomology.SiteModules (globalSectionsFunctor)
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Sheaves.RingedToposModules (pullbackAdjPushforwardModules)

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : AlgebraicSpaces B S hS}

/-- The geometric comparison of global sections of a direct image, on a chart. For a global section
`t` of `f_*E`, the global section of `E` it corresponds to takes, on a chart of `X` above the base
change of a chart `V` of `Y`, the value of the chart projection of `t` on `V`. -/
theorem pushforwardTerminalHomEquiv_hom_app_chart (f : X ⟶ Y)
    (E : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (t : ⊤_ (Sheaf (SmallEtale.topology B S hS Y.1) (Type u)) ⟶
      (smallEtaleDirectImage B S hS f).obj E)
    (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op) :
    ((smallEtaleRingedToposModulesHom B S hS f).toToposHom.pushforwardTerminalHomEquiv E t).hom.app
        j.right (terminalSheafSection (SmallEtale.topology B S hS X.1) j.right) =
      (moduleChartProjection B S hS f V j).app E
        (t.hom.app (op V) (terminalSheafSection (SmallEtale.topology B S hS Y.1) (op V))) := by
  set k := (smallEtaleRingedToposModulesHom B S hS f).toToposHom.pushforwardTerminalHomEquiv E t
  have ht : t = (((smallEtaleRingedToposModulesHom B S hS f).toToposHom.pushforwardTerminalHomEquiv
        (⊤_ (Sheaf (SmallEtale.topology B S hS X.1) (Type u)))).symm (𝟙 _)) ≫
      (smallEtaleRingedToposModulesHom B S hS f).toToposHom.pushforward.map k :=
    (Equiv.symm_apply_apply
      ((smallEtaleRingedToposModulesHom B S hS f).toToposHom.pushforwardTerminalHomEquiv E)
        t).symm.trans
      (MorphismOfTopoi.pushforwardTerminalHomEquiv_symm_eq
        (smallEtaleRingedToposModulesHom B S hS f).toToposHom E k _)
  rw [ht]
  refine Eq.trans ?_ (NatTrans.naturality_apply (moduleChartProjection B S hS f V j) k _).symm
  exact congrArg (k.hom.app j.right) (eq_terminalSheafSection _).symm

/-- The unit `M ⟶ g_*g^*M` for modules on algebraic spaces agrees on sections with that for the
morphism of small étale ringed topoi. -/
theorem modulePullbackAdjunction_unit_app_val_app (g : X ⟶ Y)
    (M : Modules.{u, u} B S hS Y.1 Y.2) (V : (SmallEtale B S hS Y.1)ᵒᵖ) (x : M.val.obj V) :
    ((modulePullbackAdjunction B S hS g).unit.app M).val.app V x =
      ((pullbackAdjPushforwardModules
        (smallEtaleRingedToposModulesHom B S hS g)).unit.app M).val.app V x := by
  have h : (modulePullbackAdjunction B S hS g).unit.app M =
      (pullbackAdjPushforwardModules (smallEtaleRingedToposModulesHom B S hS g)).unit.app M ≫
        (modulePushforwardIso B S hS g).hom.app ((modulePullback B S hS g).obj M) := by
    have h₁ := (modulePullbackAdjunction B S hS g).homEquiv_id M
    have h₂ := Adjunction.homEquiv_ofNatIsoRight_apply
      (pullbackAdjPushforwardModules (smallEtaleRingedToposModulesHom B S hS g))
      (modulePushforwardIso B S hS g) (𝟙 ((modulePullback B S hS g).obj M))
    have h₃ := (pullbackAdjPushforwardModules
      (smallEtaleRingedToposModulesHom B S hS g)).homEquiv_id M
    exact h₁.symm.trans (h₂.trans (congrArg (· ≫ _) h₃))
  exact (congrArg (fun φ : M ⟶ (modulePushforward B S hS g).obj ((modulePullback B S hS g).obj M) ↦
      φ.val.app V x) h).trans
    ((SheafOfModules.comp_val_app_apply _ _ V x).trans
      (modulePushforwardIso_hom_app_val_app B S hS g _ V _))

/-- Let `g : X ⟶ Y` be a morphism of algebraic spaces, `M` an `𝒪_Y`-module and `s` a global section
of `M`. On the chart `d.U` of a chart diagram `d` over `g`, the pullback of `s` to `g^*M` is the
section `AlgebraicGeometry.Space.modulePullbackChartSection` of the value of `s` on `d.V`. -/
theorem modulePullbackGlobalSection_val_chartDiagram (g : X ⟶ Y)
    (M : Modules.{u, u} B S hS Y.1 Y.2)
    (s : (globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj M)
    (d : ChartDiagram B S hS X.1 Y.1 g.hom) :
    (((globalSectionsPushforwardIsoSite B S hS g).hom.app
        ((modulePullback B S hS g).obj M)).hom
      (((globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).map
          ((modulePullbackAdjunction B S hS g).unit.app M)).hom s)).val (op d.U) =
      modulePullbackChartSection B S hS g M d (s.val (op d.V)) := by
  refine (congrArg (fun σ : ((modulePullback B S hS g).obj M).sections ↦ σ.val (op d.U))
    (globalSectionsPushforwardIsoSite_hom_app_apply_set g _ _)).trans ?_
  refine (pushforwardTerminalHomEquiv_hom_app_chart g _ _ d.V
    (indexOfChartDiagram B S hS g d)).trans ?_
  exact congrArg (fun z ↦ (moduleChartProjection B S hS g d.V
    (indexOfChartDiagram B S hS g d)).app
      (moduleSetSheaf B S hS X ((modulePullback B S hS g).obj M)) z)
    (modulePullbackAdjunction_unit_app_val_app g M (op d.V) (s.val (op d.V)))

end AlgebraicGeometry.Space
