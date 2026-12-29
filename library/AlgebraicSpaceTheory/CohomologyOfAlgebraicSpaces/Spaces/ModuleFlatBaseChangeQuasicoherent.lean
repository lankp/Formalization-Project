/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleFlatBaseChangeQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartDiagramIsoDetection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSourceModuleFMapCompDischarge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeMapChartFormula
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFlatBaseChangeCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFlatBaseChangeEqualizer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartDiagramCofinal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianChartDiagramsOfModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.EtaleIdealSheafRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleUnitCompJoin
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FittingIdealPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchemeTheoreticSupport
public import Preliminaries.CommutativeAlgebra.Flat.EqualizerBaseChange

/-!
# Flat base change for the direct image of a quasi-coherent module, in degree zero

Let

```
X' --g'--> X
|f'         |f
v           v
Y' --g-->  Y
```

be a cartesian square of algebraic spaces over a scheme `S` of a big fppf site `B`, with `g`
flat and `f` quasi-compact and quasi-separated.  For every quasi-coherent `𝒪_X`-module `F` the
base change map `g^*f_*F ⟶ f'_*(g')^*F` of `AlgebraicGeometry.Space.moduleBaseChangeMap` is an
isomorphism.  This is the degree-zero clause of Stacks 073K, part (1).

## Proof

Invertibility is checked on the sections over the source charts `U'` of the affine chart
diagrams `U' ⟶ V` over `g` (`AlgebraicGeometry.Space.isIso_of_bijective_affineChartDiagram`).
There `(g^*f_*F)(U') = 𝒪(U') ⊗_{𝒪(V)} (f_*F)(V)`, `f_*F` being quasi-coherent by Stacks 03M9.
The space `V ×_Y X` is quasi-compact and quasi-separated over the affine `V`, so it has an
affine étale chart `W` with relation covered by an affine chart `R'`; the sections of `f_*F`
over `V` are then the equalizer of `F(W) ⇉ F(R')`
(`AlgebraicGeometry.Space.exists_modulePushforwardCounitApp_eq`).  Base changing `W` and `R'`
along `U' ⟶ V` gives affine charts of `X'` whose rings are `𝒪(U') ⊗_{𝒪(V)} 𝒪(W)` and
`𝒪(U') ⊗_{𝒪(V)} 𝒪(R')`, over which the sections of `(g')^*F` are the base changes of `F(W)`
and `F(R')`.  The chart formula of the base change map
(`AlgebraicGeometry.Space.modulePushforwardCounitApp_moduleBaseChangeMap_unitSection`) and
flatness of `𝒪(V) ⟶ 𝒪(U')` finish the computation
(`LinearMap.bijective_liftBaseChange_of_equalizer`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Main

variable {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X}

/-- Pulling back regular functions along two morphisms in turn only depends on their composite. -/
private theorem chartDiagramPullback_comp_apply_of_eq {U V W : BigFppfOver B S hS} (φ : U ⟶ V)
    (ψ : V ⟶ W) (χ : U ⟶ W) (h : φ ≫ ψ = χ)
    (r : (Scheme.Γ.obj (op ((BigFppfOver.toScheme B S hS).obj W)))) :
    ((forget₂ CommRingCat.{u} RingCat.{u}).map
          (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map φ).op))
        (((forget₂ CommRingCat.{u} RingCat.{u}).map
          (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map ψ).op)) r) =
      ((forget₂ CommRingCat.{u} RingCat.{u}).map
        (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map χ).op)) r :=
  (chartDiagramPullback_comp_apply B S hS φ ψ r).trans (congrArg (fun m =>
    ((forget₂ CommRingCat.{u} RingCat.{u}).map
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map m).op)) r) h)

/-- The ring maps of the cube `W ×_V U'` commute. -/
theorem chartDiagramRestrict_chartBaseChangeAlong (sq : IsPullback g' f' f g)
    (d : ChartDiagram B S hS Y'.1 Y.1 g.hom) {W : SmallEtale B S hS X.1}
    (b : (SmallEtale.toOver B S hS X.1).obj W ⟶ (SmallEtale.toOver B S hS Y.1).obj d.V)
    (hb : W.1.hom ≫ f.hom = yoneda.map b ≫ d.V.1.hom) (x : chartRing B S hS Y.1 Y.2 d.V) :
    chartDiagramRestrict B S hS g'
        ⟨chartBaseChangeAlong sq d.g d.comm b hb, W, pullback.fst b d.g,
          chartBaseChangeAlong_fst sq d.g d.comm b hb⟩
        (chartDiagramRestrict B S hS f ⟨W, d.V, b, hb⟩ x) =
      chartDiagramRestrict B S hS f' (chartBaseChangeAlongDiagram sq d.g d.comm b hb)
        (chartDiagramRestrict B S hS g d x) :=
  (chartDiagramPullback_comp_apply_of_eq _ _ _ pullback.condition x).trans
    (chartDiagramPullback_comp_apply B S hS (pullback.snd b d.g) d.g x).symm

/-- **The comparison of the sections of `(g')^*F` over `W ×_V U'` with the base change of the
sections of `F` over `W` along `𝒪(V) ⟶ 𝒪(U')`** is bijective for affine charts and
quasi-coherent `F`. -/
theorem exists_bijective_liftBaseChange_unitSection (sq : IsPullback g' f' f g)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)
    (d : ChartDiagram B S hS Y'.1 Y.1 g.hom)
    (hU : IsAffine (chartScheme d.U)) (hV : IsAffine (chartScheme d.V)) {W : SmallEtale B S hS X.1}
    (b : (SmallEtale.toOver B S hS X.1).obj W ⟶ (SmallEtale.toOver B S hS Y.1).obj d.V)
    (hb : W.1.hom ≫ f.hom = yoneda.map b ≫ d.V.1.hom) (hW : IsAffine (chartScheme W)) :
    letI := chartDiagramAlgebra B S hS g d
    letI : Module (chartRing B S hS Y.1 Y.2 d.V) (F.val.obj (op W)) :=
      Module.compHom _ (chartDiagramRestrict B S hS f ⟨W, d.V, b, hb⟩)
    letI : Module (chartRing B S hS Y'.1 Y'.2 d.U)
        (((modulePullback B S hS g').obj F).val.obj
          (op (chartBaseChangeAlong sq d.g d.comm b hb))) :=
      Module.compHom _ (chartDiagramRestrict B S hS f'
        (chartBaseChangeAlongDiagram sq d.g d.comm b hb))
    ∃ θ : TensorProduct (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS Y'.1 Y'.2 d.U)
        (F.val.obj (op W)) →ₗ[chartRing B S hS Y'.1 Y'.2 d.U]
        ((modulePullback B S hS g').obj F).val.obj
          (op (chartBaseChangeAlong sq d.g d.comm b hb)),
      Function.Bijective θ ∧ ∀ (r : chartRing B S hS Y'.1 Y'.2 d.U) (p : F.val.obj (op W)),
        θ (TensorProduct.tmul _ r p) = r • modulePullbackUnitSection B S hS g' F
          ⟨chartBaseChangeAlong sq d.g d.comm b hb, W, pullback.fst b d.g,
            chartBaseChangeAlong_fst sq d.g d.comm b hb⟩ p := by
  let iRS := chartDiagramAlgebra B S hS g d
  let mRM : Module (chartRing B S hS Y.1 Y.2 d.V) (F.val.obj (op W)) :=
    Module.compHom _ (chartDiagramRestrict B S hS f ⟨W, d.V, b, hb⟩)
  let mSM' : Module (chartRing B S hS Y'.1 Y'.2 d.U)
      (((modulePullback B S hS g').obj F).val.obj
        (op (chartBaseChangeAlong sq d.g d.comm b hb))) :=
    Module.compHom _ (chartDiagramRestrict B S hS f'
      (chartBaseChangeAlongDiagram sq d.g d.comm b hb))
  let κ : ChartDiagram B S hS X'.1 X.1 g'.hom :=
    ⟨chartBaseChangeAlong sq d.g d.comm b hb, W, pullback.fst b d.g,
      chartBaseChangeAlong_fst sq d.g d.comm b hb⟩
  let e : ChartDiagram B S hS X.1 Y.1 f.hom := ⟨W, d.V, b, hb⟩
  let e' := chartBaseChangeAlongDiagram sq d.g d.comm b hb
  have hT : IsAffine (chartScheme κ.U) := isAffine_chartBaseChangeAlong sq d.g d.comm b hb hW hU hV
  let iRA : Algebra (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 W) :=
    chartDiagramAlgebra B S hS f e
  let iAB : Algebra (chartRing B S hS X.1 X.2 W) (chartRing B S hS X'.1 X'.2 κ.U) :=
    chartDiagramAlgebra B S hS g' κ
  let iSB : Algebra (chartRing B S hS Y'.1 Y'.2 d.U) (chartRing B S hS X'.1 X'.2 κ.U) :=
    chartDiagramAlgebra B S hS f' e'
  let iRB : Algebra (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X'.1 X'.2 κ.U) :=
    ((algebraMap (chartRing B S hS X.1 X.2 W) (chartRing B S hS X'.1 X'.2 κ.U)).comp
      (algebraMap (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 W))).toAlgebra
  have : IsScalarTower (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 W)
      (chartRing B S hS X'.1 X'.2 κ.U) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS Y'.1 Y'.2 d.U)
      (chartRing B S hS X'.1 X'.2 κ.U) :=
    IsScalarTower.of_algebraMap_eq (fun x => chartDiagramRestrict_chartBaseChangeAlong sq d b hb x)
  have : Algebra.IsPushout (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS Y'.1 Y'.2 d.U)
      (chartRing B S hS X.1 X.2 W) (chartRing B S hS X'.1 X'.2 κ.U) := by
    have : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj W)) :=
      hW
    have : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS Y'.1).obj d.U)) := hU
    have : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS Y.1).obj d.V)) := hV
    have hpo := isPushout_appTop_of_isPullback (isPullback_chartScheme_chartBaseChangeAlong d.g b)
    exact Algebra.IsPushout.symm (CommRingCat.isPushout_iff_isPushout.1 hpo)
  let mAM' : Module (chartRing B S hS X.1 X.2 W)
      (((modulePullback B S hS g').obj F).val.obj (op κ.U)) :=
    modulePullbackChartSectionModule B S hS g' F κ
  have : IsScalarTower (chartRing B S hS X.1 X.2 W) (chartRing B S hS X'.1 X'.2 κ.U)
      (((modulePullback B S hS g').obj F).val.obj (op κ.U)) :=
    modulePullbackChart_isScalarTower B S hS g' F κ
  have : IsScalarTower (chartRing B S hS Y'.1 Y'.2 d.U) (chartRing B S hS X'.1 X'.2 κ.U)
      (((modulePullback B S hS g').obj F).val.obj (op κ.U)) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let mRM' : Module (chartRing B S hS Y.1 Y.2 d.V)
      (((modulePullback B S hS g').obj F).val.obj (op κ.U)) :=
    Module.compHom _ (algebraMap (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X'.1 X'.2 κ.U))
  have : IsScalarTower (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 W)
      (((modulePullback B S hS g').obj F).val.obj (op κ.U)) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS Y'.1 Y'.2 d.U)
      (((modulePullback B S hS g').obj F).val.obj (op κ.U)) :=
    IsScalarTower.of_algebraMap_smul (fun x m => by
      change (chartDiagramRestrict B S hS f' e' (chartDiagramRestrict B S hS g d x)) • m =
        (chartDiagramRestrict B S hS g' κ (chartDiagramRestrict B S hS f e x)) • m
      rw [chartDiagramRestrict_chartBaseChangeAlong sq d b hb x])
  have : IsScalarTower (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 W)
      (F.val.obj (op W)) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have hu := bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite B S hS g' F hF κ
    hT hW
  refine ⟨((modulePullbackChartSectionLinear B S hS g' F κ).restrictScalars
      (chartRing B S hS Y.1 Y.2 d.V)).liftBaseChange (chartRing B S hS Y'.1 Y'.2 d.U),
    LinearMap.bijective_liftBaseChange_restrictScalars_of_isPushout _ hu, fun r p => ?_⟩
  rw [LinearMap.liftBaseChange_tmul]
  exact congrArg (r • ·)
    (modulePullbackUnitSection_eq_modulePullbackChartSection B S hS g' F κ p).symm

/-- The chart formula of the base change map at the base-changed chart `W ×_V U'`. -/
theorem modulePushforwardCounitApp_moduleBaseChangeMap_chartSection (sq : IsPullback g' f' f g)
    (F : Modules.{u, u} B S hS X.1 X.2) (d : ChartDiagram B S hS Y'.1 Y.1 g.hom)
    {W : SmallEtale B S hS X.1}
    (b : (SmallEtale.toOver B S hS X.1).obj W ⟶ (SmallEtale.toOver B S hS Y.1).obj d.V)
    (hb : W.1.hom ≫ f.hom = yoneda.map b ≫ d.V.1.hom)
    (n : ((modulePushforward B S hS f).obj F).val.obj (op d.V)) :
    modulePushforwardCounitApp B S hS f' ((modulePullback B S hS g').obj F)
        (chartBaseChangeAlongDiagram sq d.g d.comm b hb)
        ((((moduleBaseChangeMap f g f' g' sq.w).app F).val.app (op d.U)).hom
          (modulePullbackChartSection B S hS g ((modulePushforward B S hS f).obj F) d n)) =
      modulePullbackUnitSection B S hS g' F
        ⟨chartBaseChangeAlong sq d.g d.comm b hb, W, pullback.fst b d.g,
          chartBaseChangeAlong_fst sq d.g d.comm b hb⟩
        (modulePushforwardCounitApp B S hS f F ⟨W, d.V, b, hb⟩ n) := by
  refine (congrArg (fun y => modulePushforwardCounitApp B S hS f'
    ((modulePullback B S hS g').obj F) (chartBaseChangeAlongDiagram sq d.g d.comm b hb)
      ((((moduleBaseChangeMap f g f' g' sq.w).app F).val.app (op d.U)).hom y))
    (modulePullbackUnitSection_eq_modulePullbackChartSection B S hS g
      ((modulePushforward B S hS f).obj F) d n).symm).trans ?_
  exact modulePushforwardCounitApp_moduleBaseChangeMap_unitSection sq.w F
    (T := chartBaseChangeAlong sq d.g d.comm b hb) (W := W) (U' := d.U) (V := d.V)
    (pullback.fst b d.g) b (pullback.snd b d.g) d.g (chartBaseChangeAlong_fst sq d.g d.comm b hb)
    hb (chartBaseChangeAlong_snd sq d.g d.comm b hb) d.comm pullback.condition n

end Main

end AlgebraicGeometry.Space

end
