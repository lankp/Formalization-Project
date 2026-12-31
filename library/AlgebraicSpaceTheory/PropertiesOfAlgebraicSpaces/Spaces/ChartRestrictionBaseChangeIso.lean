/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartRestrictionBaseChangeConstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionIdChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import Preliminaries.CommutativeAlgebra.Flat.ClosedSubset.DirectedColimit
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Flat.ClosedSubset.FlatAlongZeroLocus
public import SchemeTheory.Divisors.NormInvertible.Recognition

/-!
# Quasi-coherence and base change of the Zariski chart restriction

The chartwise properties of a module on an algebraic space are those of
`AlgebraicGeometry.Space.restrictToChart`, its restriction to the Zariski site of the scheme of an
étale chart.

## Main results

* `AlgebraicGeometry.Space.restrictToChartSchemeIsoAtIdEtaleChart`: the Zariski restriction to a
  chart is the Zariski restriction, at the identity chart of the chart space, of the pullback of
  modules of Stacks 03LU along the chart's structure morphism.
* `AlgebraicGeometry.Space.isQuasicoherent_restrictToChart_of_isQuasicoherentOnSite`: the Zariski
  restriction of a quasi-coherent module to the scheme of an étale chart is quasi-coherent.
* `AlgebraicGeometry.Space.chartRestrictionBaseChangeIso`: the Zariski chart restriction of a
  quasi-coherent module commutes with base change.
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.AmpleLocallyClosed (pullbackModule)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The chart restriction as an identity-chart restriction -/

/-- The Zariski restriction of an `𝒪_X`-module `F` to the scheme of an étale chart `V` is the
Zariski restriction, at the identity chart, of the pullback of `F` along `V ⟶ X`. -/
def restrictToChartSchemeIsoAtIdEtaleChart (X : AlgebraicSpaces B S hS)
    (V : SmallEtale B S hS X.1) (F : Modules.{u, u} B S hS X.1 X.2) :
    restrictToChartScheme B S hS X.1 X.2 F V ≅
      restrictToChartScheme B S hS (chartSpace B S hS X V).1 (chartSpace B S hS X V).2
        ((modulePullback B S hS (chartToSpace B S hS X V)).obj F)
        (idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj V)) :=
  eqToIso (restrictToChartScheme_eq_atIdEtaleChart B S hS X V F) ≪≫
    (restrictToChartSchemeFunctor B S hS (chartSpace B S hS X V).1
        (chartSpace B S hS X V).2
        (idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj V))).mapIso
      ((modulePullbackIsoEtaleModulePullback B S hS (chartToSpace B S hS X V)
        (isEtale_chartToSpace B S hS X V)).app F).symm

/-! ### Quasi-coherence -/

/-- **The Zariski restriction of a quasi-coherent module on a representable algebraic space to the
scheme of its identity chart is quasi-coherent.** -/
theorem isQuasicoherent_restrictToChartScheme_idEtaleChart (A : BigFppfOver B S hS)
    (N : Modules.{u, u} B S hS (yoneda.obj A)
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS A))
    (hN : N.IsQuasicoherentOnSite) :
    SheafOfModules.IsQuasicoherent
      (restrictToChartScheme B S hS (yoneda.obj A)
        (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS A) N (idEtaleChart B S hS A)) := by
  set M := (representedSmallEtaleModuleEquivalence B S hS A).inverse.obj N with hMdef
  have eN : (representedSmallEtaleModuleEquivalence B S hS A).functor.obj M ≅ N :=
    (representedSmallEtaleModuleEquivalence B S hS A).counitIso.app N
  have hM : M.IsQuasicoherentOnSite :=
    (isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS A M).1
      (SheafOfModules.IsQuasicoherentOnSite.of_iso eN.symm hN)
  exact ObjectProperty.prop_of_iso
    (SheafOfModules.isQuasicoherent (chartScheme (idEtaleChart B S hS A)).ringCatSheaf)
    (restrictToChartSchemeIdEtaleChartIso B S hS A N).symm
    (_root_.AlgebraicGeometry.SmallEtale.isQuasicoherent_restrictModule
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj A) A.left.property M hM)

/-- **The Zariski restriction of a quasi-coherent `𝒪_X`-module to the scheme of an étale chart is
quasi-coherent.** -/
theorem isQuasicoherent_restrictToChart_of_isQuasicoherentOnSite (X : AlgebraicSpaces B S hS)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)
    (V : SmallEtale B S hS X.1) :
    (restrictToChart B S hS X.2 F V).IsQuasicoherent := by
  rw [restrictToChart_eq_restrictToChartScheme]
  exact ObjectProperty.prop_of_iso
    (SheafOfModules.isQuasicoherent (chartScheme V).ringCatSheaf)
    (restrictToChartSchemeIsoAtIdEtaleChart B S hS X V F).symm
    (isQuasicoherent_restrictToChartScheme_idEtaleChart B S hS
      ((SmallEtale.toOver B S hS X.1).obj V) _
      (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
        (chartToSpace B S hS X V) F hF))

/-! ### Base change -/

/-- The Zariski chart restriction of a quasi-coherent `𝒪_Z`-module `G` commutes with base change
along `a : X ⟶ Z`: for a morphism `g : W ⟶ V` over `a` of a chart of `X` to a chart of `Z`, the
pullback of `G|_V` along `g` is `(a^*G)|_W`. -/
def chartRestrictionBaseChangeIso {X Z : AlgebraicSpaces B S hS} (a : X ⟶ Z)
    (G : Modules.{u, u} B S hS Z.1 Z.2) (hG : G.IsQuasicoherentOnSite)
    (V : SmallEtale B S hS Z.1) (W : SmallEtale B S hS X.1)
    (g : W.obj.left ⟶ V.obj.left)
    (hg : yoneda.map g ≫ V.obj.hom = W.obj.hom ≫ a.hom) :
    (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g)).obj
        (restrictToChart B S hS Z.2 G V) ≅
      restrictToChart B S hS X.2 ((modulePullback B S hS a).obj G) W :=
  (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g)).mapIso
      (eqToIso (restrictToChart_eq_restrictToChartScheme B S hS Z.2 G V) ≪≫
        restrictToChartSchemeIsoAtIdEtaleChart B S hS Z V G) ≪≫
    (restrictToChartSchemeBaseChangeIso g ((chartModuleRestriction B S hS Z V).obj G)
      (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
        (chartToSpace B S hS Z V) G hG)).symm ≪≫
    (restrictToChartSchemeFunctor B S hS (chartSpace B S hS X W).1
        (chartSpace B S hS X W).2
        (idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj W))).mapIso
      (chartModuleRestrictionBaseChange B S hS a G V W g hg) ≪≫
    (restrictToChartSchemeIsoAtIdEtaleChart B S hS X W
        ((modulePullback B S hS a).obj G)).symm ≪≫
    eqToIso (restrictToChart_eq_restrictToChartScheme B S hS X.2
      ((modulePullback B S hS a).obj G) W).symm

end AlgebraicGeometry.Space
