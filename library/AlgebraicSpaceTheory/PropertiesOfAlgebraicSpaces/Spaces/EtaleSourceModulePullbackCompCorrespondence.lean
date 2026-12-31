/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleSourceModulePullbackCompCorrespondence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSourceModuleFMapChartHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondenceComp

/-!
# Morphisms out of the restriction of a pullback

Let `pU : X' ⟶ X` be an étale morphism of algebraic spaces, `f : X ⟶ Y` a morphism, `M` an
`𝒪_Y`-module and `N` an `𝒪_{X'}`-module.

## Main definitions

* `AlgebraicGeometry.Space.moduleFMapOfEtaleSourceHom`: the morphism from `M` to `pU_* N` along `f`
  that a morphism `(f^* M)|_{X'} ⟶ N` defines.

## Main results

* `AlgebraicGeometry.Space.bijective_moduleFMapOfEtaleSourceHom`: this is a bijection.
* `AlgebraicGeometry.Space.modulePullbackFMapEquiv_comp_modulePullbackEtaleSourceComparison`:
  composition with the comparison `(pU ≫ f)^* M ⟶ (f^* M)|_{X'}` in terms of morphisms along `f` and
  `pU ≫ f`.

## References

* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 083K](https://stacks.math.columbia.edu/tag/083K)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

section Source

variable {X' : AlgebraicSpaces B S hS} (pU : X' ⟶ X) (f : X ⟶ Y)
    (hU : IsEtale B S hS pU.hom)

variable (M : Modules.{u, u} B S hS Y.1 Y.2) (N : Modules.{u, u} B S hS X'.1 X'.2)

/-- The morphism from `M` to `pU_* N` along `f` that a morphism `(f^* M)|_{X'} ⟶ N` defines. -/
noncomputable def moduleFMapOfEtaleSourceHom
    (u : (etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M) ⟶ N) :
    ModuleFMap B S hS f ((modulePushforward B S hS pU).obj N) M :=
  modulePullbackFMapEquiv B S hS f ((modulePushforward B S hS pU).obj N) M
    (moduleFMapHom B S hS pU N ((modulePullback B S hS f).obj M)
      (moduleFMapOfEtaleRestrictHom B S hS pU hU N ((modulePullback B S hS f).obj M) u))

/-- Morphisms `(f^* M)|_{X'} ⟶ N` correspond to morphisms from `M` to `pU_* N` along `f`. -/
theorem bijective_moduleFMapOfEtaleSourceHom :
    Function.Bijective (moduleFMapOfEtaleSourceHom B S hS pU f hU M N) :=
  ((modulePullbackFMapEquiv B S hS f ((modulePushforward B S hS pU).obj N) M).bijective.comp
    ((modulePushforwardHomEquiv B S hS pU N
      ((modulePullback B S hS f).obj M)).symm.bijective.comp
      (moduleFMapEtaleRestrictHomEquiv B S hS pU hU N
        ((modulePullback B S hS f).obj M)).bijective))

/-- The values of `moduleFMapOfEtaleSourceHom` of `u`, composed with the counit of the direct image
along `pU`, are the values of `u` at the sections `modulePullbackChartSection` for `f`. -/
theorem modulePushforwardCounit_app_moduleFMapOfEtaleSourceHom
    (u : (etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M) ⟶ N)
    (e : ChartDiagram B S hS X'.1 Y.1 (pU ≫ f).hom) (s : M.val.obj (op e.V)) :
    (modulePushforwardCounit B S hS pU N).app (ChartDiagram.etaleUnit B S hS pU hU e.U)
        ((moduleFMapOfEtaleSourceHom B S hS pU f hU M N u).app
          (ChartDiagram.postcompSource B S hS pU f hU (pU ≫ f) rfl e) s) =
      u.val.app (op e.U)
        (modulePullbackChartSection B S hS f M
          (ChartDiagram.postcompSource B S hS pU f hU (pU ≫ f) rfl e) s) := by
  refine Eq.trans (congrArg
    ((modulePushforwardCounit B S hS pU N).app (ChartDiagram.etaleUnit B S hS pU hU e.U))
    (modulePullback_hom_val_app_chartSection B S hS f M ((modulePushforward B S hS pU).obj N)
      (moduleFMapHom B S hS pU N ((modulePullback B S hS f).obj M)
        (moduleFMapOfEtaleRestrictHom B S hS pU hU N
          ((modulePullback B S hS f).obj M) u))
      (ChartDiagram.postcompSource B S hS pU f hU (pU ≫ f) rfl e) s).symm) ?_
  refine Eq.trans (congrArg
    (fun ζ ↦ ζ.app (ChartDiagram.etaleUnit B S hS pU hU e.U)
      (modulePullbackChartSection B S hS f M
        (ChartDiagram.postcompSource B S hS pU f hU (pU ≫ f) rfl e) s))
    (modulePushforwardHomFMap_moduleFMapHom B S hS pU N
      ((modulePullback B S hS f).obj M)
      (moduleFMapOfEtaleRestrictHom B S hS pU hU N
        ((modulePullback B S hS f).obj M) u))) ?_
  exact moduleFMapOfEtaleRestrictHom_app_etaleUnit B S hS pU hU N
    ((modulePullback B S hS f).obj M) u e.U
    (modulePullbackChartSection B S hS f M
      (ChartDiagram.postcompSource B S hS pU f hU (pU ≫ f) rfl e) s)

/-- Let `Ξ` be the composition with the counit of the direct image along `pU`, on morphisms along
`f`. Under the correspondence of morphisms out of a pullback with morphisms along a morphism, the
composite of `modulePullbackEtaleSourceComparison` and `u` is `Ξ` of `moduleFMapOfEtaleSourceHom` of
`u`. -/
theorem modulePullbackFMapEquiv_comp_modulePullbackEtaleSourceComparison
    (Ξ : ModuleFMap B S hS f ((modulePushforward B S hS pU).obj N) M →
      ModuleFMap B S hS (pU ≫ f) N M)
    (happ : ∀ (ξ : ModuleFMap B S hS f ((modulePushforward B S hS pU).obj N) M)
        (e : ChartDiagram B S hS X'.1 Y.1 (pU ≫ f).hom) (s : M.val.obj (op e.V)),
      (Ξ ξ).app e s =
        (modulePushforwardCounit B S hS pU N).app
          (ChartDiagram.etaleUnit B S hS pU hU e.U)
          (ξ.app (ChartDiagram.postcompSource B S hS pU f hU (pU ≫ f) rfl e) s))
    (u : (etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M) ⟶ N) :
    modulePullbackFMapEquiv B S hS (pU ≫ f) N M
        (modulePullbackEtaleSourceComparison B S hS pU f hU (pU ≫ f) rfl M ≫ u) =
      Ξ (moduleFMapOfEtaleSourceHom B S hS pU f hU M N u) := by
  refine ModuleFMap.ext B S hS (funext fun e ↦ funext fun s ↦ ?_)
  refine Eq.trans (modulePullback_hom_val_app_chartSection B S hS (pU ≫ f) M N
    (modulePullbackEtaleSourceComparison B S hS pU f hU (pU ≫ f) rfl M ≫ u) e s).symm ?_
  refine Eq.trans (congrArg (fun w ↦ u.val.app (op e.U) w)
    (modulePullbackEtaleSourceComparison_chartSection B S hS pU f hU (pU ≫ f) rfl M e s)) ?_
  exact ((happ (moduleFMapOfEtaleSourceHom B S hS pU f hU M N u) e s).trans
    (modulePushforwardCounit_app_moduleFMapOfEtaleSourceHom B S hS pU f hU M N u e s)).symm

end Source

end AlgebraicGeometry.Space
