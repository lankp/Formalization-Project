/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleFlatBaseChangeQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DefiningIdealEtaleRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchemeTheoreticSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartDiagramIsoDetection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageSectionsEqualizer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSourceModuleFMapCompDischarge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeMapChartFormula
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFlatBaseChangeCharts
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.CommutativeAlgebra.Flat.EqualizerBaseChange

/-!
# Sections of the pullback of a quasi-coherent module over a base-changed chart

Consider a cartesian square of algebraic spaces with `X' = X ×_Y Y'`, a quasi-coherent module `F` on
`X` and affine étale charts `W` of `X`, `V` of `Y` and `U'` of `Y'` with morphisms `W ⟶ V` and `U' ⟶
V`. The sections of the pullback of `F` to `X'` over `W ×_V U'` are `𝒪(U') ⊗_{𝒪(V)} F(W)`.

## Main results

* `AlgebraicGeometry.Space.exists_bijective_liftBaseChange_unitSection`: the isomorphism
  `𝒪(U') ⊗_{𝒪(V)} F(W) ⟶ (g'^* F)(W ×_V U')`.
* `AlgebraicGeometry.Space.modulePushforwardCounitApp_moduleBaseChangeMap_chartSection`: the base
  change morphism `g^* f_* F ⟶ f'_* g'^* F` on these sections.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Main

variable {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X}

/-- The pullback of functions along `ψ` and then along `φ` is the pullback along `φ ≫ ψ`. -/
private theorem chartDiagramPullback_comp_apply_of_eq {U V W : BigFppfOver B S hS} (φ : U ⟶ V)
    (ψ : V ⟶ W) (χ : U ⟶ W) (h : φ ≫ ψ = χ)
    (r : (Scheme.Γ.obj (op ((BigFppfOver.toScheme B S hS).obj W)))) :
    ((forget₂ CommRingCat.{u} RingCat.{u}).map
          (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map φ).op))
        (((forget₂ CommRingCat.{u} RingCat.{u}).map
          (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map ψ).op)) r) =
      ((forget₂ CommRingCat.{u} RingCat.{u}).map
        (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map χ).op)) r :=
  (chartDiagramPullback_comp_apply B S hS φ ψ r).trans (congrArg (fun m ↦
    ((forget₂ CommRingCat.{u} RingCat.{u}).map
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map m).op)) r) h)

/-- The two ring homomorphisms from `𝒪(V)` to `𝒪(W ×_V U')`, through `𝒪(W)` and through `𝒪(U')`, are
equal. -/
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

/-- Let `B` be the pushout of `S` and `A` over `R`, `M` an `A`-module and `Q` a `B`-module. An
`A`-linear map `τ : M ⟶ Q` with bijective `B`-linear extension gives a bijective `S`-linear map
`S ⊗_R M ⟶ Q`, `s ⊗ m ↦ s τ(m)`. -/
theorem _root_.Algebra.IsPushout.exists_bijective_tmul_eq_smul
    {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra A B] [Algebra S B] [Algebra R B]
    [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
    {M Q : Type*} [AddCommGroup M] [Module A M] [Module R M] [AddCommGroup Q] [Module B Q]
    [Module A Q] [IsScalarTower A B Q] [Module S Q]
    (hM : ∀ (r : R) (m : M), algebraMap R A r • m = r • m)
    (hQ : ∀ (s : S) (q : Q), algebraMap S B s • q = s • q)
    (τ : M →ₗ[A] Q) (hτ : Function.Bijective (τ.liftBaseChange B)) :
    ∃ θ : TensorProduct R S M →ₗ[S] Q, Function.Bijective θ ∧
      ∀ s m, θ (TensorProduct.tmul R s m) = s • τ m := by
  have := IsScalarTower.of_algebraMap_smul hM
  have := IsScalarTower.of_algebraMap_smul hQ
  let : Module R Q := Module.compHom Q (algebraMap R B)
  have h (r : R) (q : Q) : algebraMap R B r • q = r • q := rfl
  have : IsScalarTower R A Q := IsScalarTower.of_algebraMap_smul fun r q ↦ by
    rw [← IsScalarTower.algebraMap_smul B, ← IsScalarTower.algebraMap_apply, h]
  have : IsScalarTower R S Q := IsScalarTower.of_algebraMap_smul fun r q ↦ by
    rw [← IsScalarTower.algebraMap_smul B, ← IsScalarTower.algebraMap_apply, h]
  exact ⟨(τ.restrictScalars R).liftBaseChange S,
    LinearMap.bijective_liftBaseChange_restrictScalars_of_isPushout _ hτ,
    fun s m ↦ LinearMap.liftBaseChange_tmul ..⟩

/-- For affine charts `U'` of `Y'`, `V` of `Y` and `W` of `X`, the ring of functions of `W ×_V U'`
is the pushout of the rings of functions of `W` and `U'` over that of `V`. -/
theorem isPushout_chartRing_chartBaseChangeAlong (sq : IsPullback g' f' f g)
    (d : ChartDiagram B S hS Y'.1 Y.1 g.hom)
    (hU : IsAffine (chartScheme d.U)) (hV : IsAffine (chartScheme d.V)) {W : SmallEtale B S hS X.1}
    (b : (SmallEtale.toOver B S hS X.1).obj W ⟶ (SmallEtale.toOver B S hS Y.1).obj d.V)
    (hb : W.1.hom ≫ f.hom = yoneda.map b ≫ d.V.1.hom) (hW : IsAffine (chartScheme W)) :
    letI := chartDiagramAlgebra B S hS g d
    letI := chartDiagramAlgebra B S hS f ⟨W, d.V, b, hb⟩
    letI : Algebra (chartRing B S hS X.1 X.2 W)
        (chartRing B S hS X'.1 X'.2 (chartBaseChangeAlong sq d.g d.comm b hb)) :=
      chartDiagramAlgebra B S hS g'
        ⟨chartBaseChangeAlong sq d.g d.comm b hb, W, pullback.fst b d.g,
      chartBaseChangeAlong_fst sq d.g d.comm b hb⟩
    letI := chartDiagramAlgebra B S hS f' (chartBaseChangeAlongDiagram sq d.g d.comm b hb)
    letI : Algebra (chartRing B S hS Y.1 Y.2 d.V)
        (chartRing B S hS X'.1 X'.2 (chartBaseChangeAlong sq d.g d.comm b hb)) :=
      ((algebraMap (chartRing B S hS X.1 X.2 W)
        (chartRing B S hS X'.1 X'.2 (chartBaseChangeAlong sq d.g d.comm b hb))).comp
        (algebraMap (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 W))).toAlgebra
    ∃ (_ : IsScalarTower (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 W)
        (chartRing B S hS X'.1 X'.2 (chartBaseChangeAlong sq d.g d.comm b hb)))
      (_ : IsScalarTower (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS Y'.1 Y'.2 d.U)
        (chartRing B S hS X'.1 X'.2 (chartBaseChangeAlong sq d.g d.comm b hb))),
      Algebra.IsPushout (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS Y'.1 Y'.2 d.U)
        (chartRing B S hS X.1 X.2 W)
        (chartRing B S hS X'.1 X'.2 (chartBaseChangeAlong sq d.g d.comm b hb)) := by
  let := chartDiagramAlgebra B S hS g d
  let := chartDiagramAlgebra B S hS f ⟨W, d.V, b, hb⟩
  let : Algebra (chartRing B S hS X.1 X.2 W)
        (chartRing B S hS X'.1 X'.2 (chartBaseChangeAlong sq d.g d.comm b hb)) :=
    chartDiagramAlgebra B S hS g'
        ⟨chartBaseChangeAlong sq d.g d.comm b hb, W, pullback.fst b d.g,
      chartBaseChangeAlong_fst sq d.g d.comm b hb⟩
  let := chartDiagramAlgebra B S hS f' (chartBaseChangeAlongDiagram sq d.g d.comm b hb)
  let : Algebra (chartRing B S hS Y.1 Y.2 d.V)
        (chartRing B S hS X'.1 X'.2 (chartBaseChangeAlong sq d.g d.comm b hb)) :=
    ((algebraMap (chartRing B S hS X.1 X.2 W)
        (chartRing B S hS X'.1 X'.2 (chartBaseChangeAlong sq d.g d.comm b hb))).comp
        (algebraMap (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 W))).toAlgebra
  have h₁ : IsScalarTower (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 W)
      (chartRing B S hS X'.1 X'.2 (chartBaseChangeAlong sq d.g d.comm b hb)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h₂ : IsScalarTower (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS Y'.1 Y'.2 d.U)
      (chartRing B S hS X'.1 X'.2 (chartBaseChangeAlong sq d.g d.comm b hb)) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ chartDiagramRestrict_chartBaseChangeAlong sq d b hb x
  refine ⟨h₁, h₂, ?_⟩
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj W)) :=
    hW
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj
    ((SmallEtale.toOver B S hS Y'.1).obj d.U)) := hU
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj
    ((SmallEtale.toOver B S hS Y.1).obj d.V)) := hV
  have h := isPushout_appTop_of_isPullback (isPullback_chartScheme_chartBaseChangeAlong d.g b)
  exact Algebra.IsPushout.symm (CommRingCat.isPushout_iff_isPushout.1 h)

/-- Let `F` be a quasi-coherent module on `X`, and `W`, `V` and `U'` affine. The map `𝒪(U') ⊗_{𝒪(V)}
F(W) ⟶ (g'^* F)(W ×_V U')`, `r ⊗ p ↦ r • g'^* p`, is bijective. -/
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
  let := chartDiagramAlgebra B S hS g d
  let κ : ChartDiagram B S hS X'.1 X.1 g'.hom :=
    ⟨chartBaseChangeAlong sq d.g d.comm b hb, W, pullback.fst b d.g,
      chartBaseChangeAlong_fst sq d.g d.comm b hb⟩
  let e : ChartDiagram B S hS X.1 Y.1 f.hom := ⟨W, d.V, b, hb⟩
  let e' := chartBaseChangeAlongDiagram sq d.g d.comm b hb
  let : Module (chartRing B S hS Y.1 Y.2 d.V) (F.val.obj (op W)) :=
    Module.compHom _ (chartDiagramRestrict B S hS f e)
  let : Module (chartRing B S hS Y'.1 Y'.2 d.U) (((modulePullback B S hS g').obj F).val.obj
      (op κ.U)) := Module.compHom _ (chartDiagramRestrict B S hS f' e')
  let : Algebra (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 W) :=
    chartDiagramAlgebra B S hS f e
  let : Algebra (chartRing B S hS X.1 X.2 W) (chartRing B S hS X'.1 X'.2 κ.U) :=
    chartDiagramAlgebra B S hS g' κ
  let : Algebra (chartRing B S hS Y'.1 Y'.2 d.U) (chartRing B S hS X'.1 X'.2 κ.U) :=
    chartDiagramAlgebra B S hS f' e'
  let : Algebra (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X'.1 X'.2 κ.U) :=
    ((algebraMap (chartRing B S hS X.1 X.2 W) (chartRing B S hS X'.1 X'.2 κ.U)).comp
      (algebraMap (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 W))).toAlgebra
  obtain ⟨_, _, _⟩ := isPushout_chartRing_chartBaseChangeAlong sq d hU hV b hb hW
  let := modulePullbackChartSectionModule B S hS g' F κ
  have := modulePullbackChart_isScalarTower B S hS g' F κ
  obtain ⟨θ, hθ, h⟩ := Algebra.IsPushout.exists_bijective_tmul_eq_smul
    (R := chartRing B S hS Y.1 Y.2 d.V) (S := chartRing B S hS Y'.1 Y'.2 d.U)
    (A := chartRing B S hS X.1 X.2 W) (B := chartRing B S hS X'.1 X'.2 κ.U)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (modulePullbackChartSectionLinear B S hS g' F κ)
    (bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite B S hS g' F hF κ
      (isAffine_chartBaseChangeAlong sq d.g d.comm b hb hW hU hV) hW)
  exact ⟨θ, hθ, fun r p ↦ (h r p).trans (congrArg (r • ·)
    (modulePullbackUnitSection_eq_modulePullbackChartSection B S hS g' F κ p).symm)⟩

/-- The base change morphism `g^* f_* F ⟶ f'_* g'^* F` sends the pullback of a section `n` of `f_*
F` over `V` to a section whose restriction to `W ×_V U'` is the pullback of the restriction of `n`
to `W`. -/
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
  refine (congrArg (fun y ↦ modulePushforwardCounitApp B S hS f'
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
