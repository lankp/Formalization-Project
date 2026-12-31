/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BaseChangePushforwardTensorIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.BaseChangeChartRingTensor
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPushforwardAffine
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctionsPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartDiagramBaseChangeComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSourceModuleFMapCompDischarge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalFunctionsPullbackChart
public import Preliminaries.ModulesOnSites.Sheaf.TensorByBaseModuleOfHomLinearIso

/-!
# The direct image of an inverse image along a base change of affine bases

For a cartesian square with affine bases `Y = Spec A` and `Y' = Spec B` and a quasi-coherent module
`𝓕` on `X`, the direct image `g'_* (g')^* 𝓕` along `g' : X' ⟶ X` is `𝓕 ⊗_A B`. The morphism is
defined on the sections over each chart; over an affine chart it is an isomorphism.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- The square of the charts `U` and `V₀` over `f : X ⟶ Y`. -/
def baseChartHomDiagram (f : X ⟶ Y) (V₀ : SmallEtale B S hS Y.1) [IsIso V₀.obj.hom]
    (U : SmallEtale B S hS X.1) : ChartDiagram B S hS X.1 Y.1 f.hom where
  U := U
  V := V₀
  g := baseChartHom B S hS f V₀ U
  comm := (yoneda_map_baseChartHom_comp B S hS f V₀ U).symm

/-- The homomorphism `A ⟶ 𝒪_X(U)` is the pullback of functions along `baseChartHom`. -/
theorem baseChartRingHom_apply (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1}
    (hV₀ : IsTerminal V₀) [IsIso V₀.obj.hom] (U : SmallEtale B S hS X.1)
    (a : baseChartRing B S hS Y V₀) :
    baseChartRingHom B S hS f hV₀ (op U) a =
      ((BigFppfOver.toScheme B S hS).map (baseChartHom B S hS f V₀ U)).appTop.hom a := by
  have hs : ((globalSectionsChartRingEquiv B S hS Y hV₀).symm a).1 (op V₀) = a :=
    (globalSectionsChartRingEquiv B S hS Y hV₀).apply_symm_apply a
  have key : ((globalSectionsRingHomSite B S hS f)
        ((globalSectionsChartRingEquiv B S hS Y hV₀).symm a)).1 (op U) =
      chartDiagramPullback B S hS f (baseChartHomDiagram B S hS f V₀ U)
        (((globalSectionsChartRingEquiv B S hS Y hV₀).symm a).1 (op V₀)) :=
    globalSectionsRingHomSite_val_chartDiagram B S hS f _ (baseChartHomDiagram B S hS f V₀ U)
  rw [hs] at key
  exact key

/-- The morphism `baseChartHom` is natural in the chart `U`. -/
theorem toOver_map_comp_baseChartHom (f : X ⟶ Y) (V₀ : SmallEtale B S hS Y.1)
    [IsIso V₀.obj.hom] {U U' : SmallEtale B S hS X.1} (h : U' ⟶ U) :
    (SmallEtale.toOver B S hS X.1).map h ≫ baseChartHom B S hS f V₀ U =
      baseChartHom B S hS f V₀ U' := by
  apply yoneda.map_injective
  have hw : yoneda.map ((SmallEtale.toOver B S hS X.1).map h) ≫ U.obj.hom = U'.obj.hom :=
    CostructuredArrow.w h.hom
  rw [Functor.map_comp, yoneda_map_baseChartHom, yoneda_map_baseChartHom, ← Category.assoc, hw]

/-- The morphism from the constant presheaf `A` to `𝒪_X` that is over `U` the pullback of functions
along `baseChartHom`. -/
def geometricCoefficientMap (f : X ⟶ Y) (V₀ : SmallEtale B S hS Y.1) [IsIso V₀.obj.hom] :
    DCAG.TensorByBaseModule.constantRingPresheaf (C := SmallEtale B S hS X.1)
        (baseChartRing B S hS Y V₀) ⟶ (structureSheaf B S hS X.1 X.2).obj where
  app U := CommRingCat.ofHom
    (((BigFppfOver.toScheme B S hS).map (baseChartHom B S hS f V₀ U.unop)).appTop.hom)
  naturality {U W} g := by
    refine (Category.id_comp _).trans (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_))
    conv_lhs => rw [← toOver_map_comp_baseChartHom B S hS f V₀ g.unop]
    rw [Functor.map_comp, Scheme.Hom.comp_appTop]
    rfl

/-- The morphisms `baseChartCoefficientMap` and `geometricCoefficientMap` are equal. -/
theorem baseChartCoefficientMap_eq (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1}
    (hV₀ : IsTerminal V₀) [IsIso V₀.obj.hom] :
    baseChartCoefficientMap B S hS f hV₀ = geometricCoefficientMap B S hS f V₀ :=
  NatTrans.ext (funext fun U ↦
    CommRingCat.hom_ext (RingHom.ext fun a ↦ baseChartRingHom_apply B S hS f hV₀ U.unop a))

namespace BaseChangeDiagram

variable {B S hS} (D : BaseChangeDiagram B S hS)
  (hg' : yoneda.relativelyRepresentable D.g'.hom)
  (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom]
  (V₀' : SmallEtale B S hS D.Y'.1) [IsIso V₀'.obj.hom]
  (U : SmallEtale B S hS D.X.1)

/-- The ring `𝒪_X(U)` as an `A`-algebra. -/
@[instance_reducible]
def chartBaseAlgebra : Algebra (baseChartRing B S hS D.Y V₀)
    (chartRing B S hS D.X.1 D.X.2 U) :=
  baseChartAlgebra B S hS D.f V₀ U

/-- The ring `𝒪_{X'}(U ×_X X')` as an `A`-algebra. -/
@[instance_reducible]
def chartBaseChangeAlgebra : Algebra (baseChartRing B S hS D.Y V₀)
    (chartRing B S hS D.X'.1 D.X'.2 (D.baseChangeChart hg' U)) :=
  D.baseChangeChartAlgebra hg' V₀ U

/-- The ring `𝒪_{X'}(U ×_X X')` as an `𝒪_X(U)`-algebra. -/
@[instance_reducible]
def chartBaseChangeChartAlgebra : Algebra (chartRing B S hS D.X.1 D.X.2 U)
    (chartRing B S hS D.X'.1 D.X'.2 (D.baseChangeChart hg' U)) :=
  D.baseChangeChartChartAlgebra hg' U

/-- The pullback of functions `B ⟶ 𝒪_{X'}(U ×_X X')`. -/
def baseChangeChartBaseHom : baseChartRing B S hS D.Y' V₀' →+*
    chartRing B S hS D.X'.1 D.X'.2 (D.baseChangeChart hg' U) :=
  ((BigFppfOver.toScheme B S hS).map
    (baseChartHom B S hS D.f' V₀' (D.baseChangeChart hg' U))).appTop.hom

/-- The rings `A`, `𝒪_X(U)` and `𝒪_{X'}(U ×_X X')` form a scalar tower. -/
theorem isScalarTower_baseChangeChart :
    letI := D.chartBaseAlgebra V₀ U
    letI := D.chartBaseChangeAlgebra hg' V₀ U
    letI := D.chartBaseChangeChartAlgebra hg' U
    IsScalarTower (baseChartRing B S hS D.Y V₀) (chartRing B S hS D.X.1 D.X.2 U)
      (chartRing B S hS D.X'.1 D.X'.2 (D.baseChangeChart hg' U)) :=
  let := D.chartBaseAlgebra V₀ U
  let := D.chartBaseChangeAlgebra hg' V₀ U
  let := D.chartBaseChangeChartAlgebra hg' U
  IsScalarTower.of_algebraMap_eq fun a ↦
    (D.appTop_baseChangeChart_projection hg' V₀ U a).symm

/-- The pullback of functions `B ⟶ 𝒪_{X'}(U ×_X X')` as an `A`-linear map. -/
def baseChangeChartBaseLinear :
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    letI := D.chartBaseChangeAlgebra hg' V₀ U
    (baseChartRing B S hS D.Y' V₀') →ₗ[baseChartRing B S hS D.Y V₀]
      chartRing B S hS D.X'.1 D.X'.2 (D.baseChangeChart hg' U) :=
  letI := baseChartAlgebra B S hS D.g V₀ V₀'
  letI := D.chartBaseChangeAlgebra hg' V₀ U
  { toFun := D.baseChangeChartBaseHom hg' V₀' U
    map_add' := map_add _
    map_smul' := fun a b ↦ by
      change D.baseChangeChartBaseHom hg' V₀' U
          (algebraMap (baseChartRing B S hS D.Y V₀) _ a * b) =
        algebraMap (baseChartRing B S hS D.Y V₀) _ a * D.baseChangeChartBaseHom hg' V₀' U b
      rw [map_mul]
      exact congrArg (fun y ↦ y * D.baseChangeChartBaseHom hg' V₀' U b)
        (D.appTop_baseChangeChart_base hg' V₀ V₀' U a) }

/-- The `𝒪_X(U)`-linear map `𝒪_X(U) ⊗_A B ⟶ 𝒪_{X'}(U ×_X X')` that takes `c ⊗ b` to the product of
the pullbacks. -/
def chartRingTensorHom :
    letI := D.chartBaseAlgebra V₀ U
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    letI := D.chartBaseChangeChartAlgebra hg' U
    chartRing B S hS D.X.1 D.X.2 U ⊗[baseChartRing B S hS D.Y V₀]
        (baseChartRing B S hS D.Y' V₀') →ₗ[chartRing B S hS D.X.1 D.X.2 U]
      chartRing B S hS D.X'.1 D.X'.2 (D.baseChangeChart hg' U) :=
  letI := D.chartBaseAlgebra V₀ U
  letI := baseChartAlgebra B S hS D.g V₀ V₀'
  letI := D.chartBaseChangeAlgebra hg' V₀ U
  letI := D.chartBaseChangeChartAlgebra hg' U
  haveI := D.isScalarTower_baseChangeChart hg' V₀ U
  (D.baseChangeChartBaseLinear hg' V₀ V₀' U).liftBaseChange
    (chartRing B S hS D.X.1 D.X.2 U)

/-- The map `chartRingTensorHom` takes `c ⊗ b` to `c` times the pullback of `b`. -/
theorem chartRingTensorHom_tmul (c : chartRing B S hS D.X.1 D.X.2 U)
    (b : baseChartRing B S hS D.Y' V₀') :
    letI := D.chartBaseAlgebra V₀ U
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    letI := D.chartBaseChangeChartAlgebra hg' U
    D.chartRingTensorHom hg' V₀ V₀' U (c ⊗ₜ[baseChartRing B S hS D.Y V₀] b) =
      c • D.baseChangeChartBaseHom hg' V₀' U b := rfl

/-- The map `𝒪_X(U) ⊗_A B ⟶ 𝒪_{X'}(U ×_X X')` is bijective for affine charts. -/
theorem bijective_chartRingTensorHom [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')]
    [IsAffine (chartScheme U)] :
    letI := D.chartBaseAlgebra V₀ U
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    Function.Bijective (D.chartRingTensorHom hg' V₀ V₀' U) := by
  let := D.chartBaseAlgebra V₀ U
  let := baseChartAlgebra B S hS D.g V₀ V₀'
  let := D.chartBaseChangeAlgebra hg' V₀ U
  let := D.chartBaseChangeChartAlgebra hg' U
  have := D.isScalarTower_baseChangeChart hg' V₀ U
  let e : chartRing B S hS D.X.1 D.X.2 U ⊗[baseChartRing B S hS D.Y V₀]
        (baseChartRing B S hS D.Y' V₀') ≃ₐ[chartRing B S hS D.X.1 D.X.2 U]
      chartRing B S hS D.X'.1 D.X'.2 (D.baseChangeChart hg' U) :=
    D.chartRingTensorAlgEquivChart hg' V₀ V₀' U
  have h : D.chartRingTensorHom hg' V₀ V₀' U = e.toLinearMap :=
    TensorProduct.AlgebraTensorModule.ext fun c b ↦ by
      rw [D.chartRingTensorHom_tmul hg' V₀ V₀' U c b, Algebra.smul_def]
      exact (D.chartRingTensorAlgEquiv_tmul hg' V₀ V₀' U c b).symm
  rw [h]
  exact e.bijective

/-- The sections of `(g')^* 𝓕` over `U ×_X X'` as an `𝒪_X(U)`-module. -/
@[instance_reducible]
def pushforwardSectionsModule : Module (chartRing B S hS D.X.1 D.X.2 U)
    (((modulePullback B S hS D.g').obj D.F).val.obj (op (D.baseChangeChart hg' U))) :=
  modulePullbackChartSectionModule B S hS D.g' D.F (D.baseChangeChartDiagram hg' U)

/-- The actions of `𝒪_X(U)` and `𝒪_{X'}(U ×_X X')` on the sections of `(g')^* 𝓕` form a tower. -/
theorem isScalarTower_pushforwardSections :
    letI := D.chartBaseChangeChartAlgebra hg' U
    letI := D.pushforwardSectionsModule hg' U
    IsScalarTower (chartRing B S hS D.X.1 D.X.2 U)
      (chartRing B S hS D.X'.1 D.X'.2 (D.baseChangeChart hg' U))
      (((modulePullback B S hS D.g').obj D.F).val.obj (op (D.baseChangeChart hg' U))) :=
  modulePullbackChart_isScalarTower B S hS D.g' D.F (D.baseChangeChartDiagram hg' U)

/-- The `𝒪_X(U)`-linear map `𝓕(U) ⊗ (𝒪_X(U) ⊗_A B) ⟶ ((g')^* 𝓕)(U ×_X X')` that takes `s ⊗ (c ⊗ b)`
to `c b · (g')^* s`. -/
def pushforwardTensorAppLinear :
    letI := D.chartBaseAlgebra V₀ U
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    letI := D.pushforwardSectionsModule hg' U
    (D.F.val.obj (op U) ⊗[chartRing B S hS D.X.1 D.X.2 U]
        (chartRing B S hS D.X.1 D.X.2 U ⊗[baseChartRing B S hS D.Y V₀]
          (baseChartRing B S hS D.Y' V₀'))) →ₗ[chartRing B S hS D.X.1 D.X.2 U]
      (((modulePullback B S hS D.g').obj D.F).val.obj (op (D.baseChangeChart hg' U))) := by
  letI := D.chartBaseAlgebra V₀ U
  letI := baseChartAlgebra B S hS D.g V₀ V₀'
  letI := D.chartBaseChangeChartAlgebra hg' U
  letI := D.pushforwardSectionsModule hg' U
  haveI := D.isScalarTower_pushforwardSections hg' U
  let base : chartRing B S hS D.X'.1 D.X'.2 (D.baseChangeChart hg' U)
        ⊗[chartRing B S hS D.X.1 D.X.2 U] (D.F.val.obj (op U)) →ₗ[
          chartRing B S hS D.X'.1 D.X'.2 (D.baseChangeChart hg' U)]
      (((modulePullback B S hS D.g').obj D.F).val.obj (op (D.baseChangeChart hg' U))) :=
    modulePullbackChartBaseChange B S hS D.g' D.F (D.baseChangeChartDiagram hg' U)
  exact LinearMap.restrictScalars (chartRing B S hS D.X.1 D.X.2 U) base ∘ₗ
    LinearMap.rTensor (D.F.val.obj (op U)) (D.chartRingTensorHom hg' V₀ V₀' U) ∘ₗ
    (TensorProduct.comm (chartRing B S hS D.X.1 D.X.2 U) (D.F.val.obj (op U))
      (chartRing B S hS D.X.1 D.X.2 U ⊗[baseChartRing B S hS D.Y V₀]
        (baseChartRing B S hS D.Y' V₀'))).toLinearMap

/-- The map `pushforwardTensorAppLinear` takes `s ⊗ (c ⊗ b)` to `c b · (g')^* s`. -/
theorem pushforwardTensorAppLinear_tmul (s : D.F.val.obj (op U))
    (c : chartRing B S hS D.X.1 D.X.2 U) (b : baseChartRing B S hS D.Y' V₀') :
    letI := D.chartBaseAlgebra V₀ U
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    letI := D.chartBaseChangeChartAlgebra hg' U
    letI := D.pushforwardSectionsModule hg' U
    letI := chartDiagramAlgebra B S hS D.g' (D.baseChangeChartDiagram hg' U)
    D.pushforwardTensorAppLinear hg' V₀ V₀' U
        (s ⊗ₜ[chartRing B S hS D.X.1 D.X.2 U] (c ⊗ₜ[baseChartRing B S hS D.Y V₀] b)) =
      modulePullbackChartBaseChange B S hS D.g' D.F (D.baseChangeChartDiagram hg' U)
        (D.chartRingTensorHom hg' V₀ V₀' U (c ⊗ₜ[baseChartRing B S hS D.Y V₀] b) ⊗ₜ s) := rfl

/-- The map `pushforwardTensorAppLinear` is bijective for affine charts and a quasi-coherent `𝓕`. -/
theorem bijective_pushforwardTensorAppLinear [IsAffine (chartScheme V₀)]
    [IsAffine (chartScheme V₀')] [IsAffine (chartScheme U)] :
    letI := D.chartBaseAlgebra V₀ U
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    letI := D.pushforwardSectionsModule hg' U
    Function.Bijective (D.pushforwardTensorAppLinear hg' V₀ V₀' U) := by
  let := D.chartBaseAlgebra V₀ U
  let := baseChartAlgebra B S hS D.g V₀ V₀'
  let := D.chartBaseChangeChartAlgebra hg' U
  let := D.pushforwardSectionsModule hg' U
  have := D.isScalarTower_pushforwardSections hg' U
  have hbase : Function.Bijective
      (modulePullbackChartBaseChange B S hS D.g' D.F (D.baseChangeChartDiagram hg' U)) :=
    bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite B S hS D.g' D.F
      D.isQuasicoherent (D.baseChangeChartDiagram hg' U)
      (D.isAffine_chartScheme_baseChangeChart hg' V₀ V₀' U) ‹IsAffine (chartScheme U)›
  let eγ := LinearEquiv.ofBijective (D.chartRingTensorHom hg' V₀ V₀' U)
    (D.bijective_chartRingTensorHom hg' V₀ V₀' U)
  have hrt : Function.Bijective
      (LinearMap.rTensor (D.F.val.obj (op U)) (D.chartRingTensorHom hg' V₀ V₀' U)) :=
    (LinearEquiv.rTensor (D.F.val.obj (op U)) eγ).bijective
  exact hbase.comp (hrt.comp
    (TensorProduct.comm (chartRing B S hS D.X.1 D.X.2 U) (D.F.val.obj (op U))
      (chartRing B S hS D.X.1 D.X.2 U ⊗[baseChartRing B S hS D.Y V₀]
        (baseChartRing B S hS D.Y' V₀'))).bijective)

/-- The morphism `U' ×_X X' ⟶ U ×_X X'` of a morphism `U' ⟶ U` of charts. -/
def baseChangeChartMap {U U' : SmallEtale B S hS D.X.1} (k : U' ⟶ U) :
    D.baseChangeChart hg' U' ⟶ D.baseChangeChart hg' U :=
  (smallBaseChange B S hS D.g' hg').map k

/-- The projections `U ×_X X' ⟶ U` are natural in `U`. -/
theorem toOver_map_baseChange_comp_projection {U U' : SmallEtale B S hS D.X.1} (k : U' ⟶ U) :
    (SmallEtale.toOver B S hS D.X'.1).map (D.baseChangeChartMap hg' k) ≫
        D.baseChangeChartProjection hg' U =
      D.baseChangeChartProjection hg' U' ≫ (SmallEtale.toOver B S hS D.X.1).map k :=
  (smallBaseChangeProjection B S hS D.g' hg').naturality k

/-- The restriction of functions from `U ×_X X'` to `U' ×_X X'`. -/
def baseChangeChartRestrict {U U' : SmallEtale B S hS D.X.1} (k : U' ⟶ U) :
    chartRing B S hS D.X'.1 D.X'.2 (D.baseChangeChart hg' U) →+*
      chartRing B S hS D.X'.1 D.X'.2 (D.baseChangeChart hg' U') :=
  chartRestrict (hF := D.X'.2) (D.baseChangeChartMap hg' k)

/-- The pullback `𝒪_X(U) ⟶ 𝒪_{X'}(U ×_X X')` commutes with restriction. -/
theorem baseChangeChartRestrict_algebraMap {U U' : SmallEtale B S hS D.X.1} (k : U' ⟶ U)
    (x : chartRing B S hS D.X.1 D.X.2 U) :
    letI := D.chartBaseChangeChartAlgebra hg' U
    letI := D.chartBaseChangeChartAlgebra hg' U'
    D.baseChangeChartRestrict hg' k
        (algebraMap (chartRing B S hS D.X.1 D.X.2 U)
          (chartRing B S hS D.X'.1 D.X'.2 (D.baseChangeChart hg' U)) x) =
      algebraMap (chartRing B S hS D.X.1 D.X.2 U')
        (chartRing B S hS D.X'.1 D.X'.2 (D.baseChangeChart hg' U'))
        (chartRestrict (hF := D.X.2) k x) := by
  have h2 : ((BigFppfOver.toScheme B S hS).map (D.baseChangeChartProjection hg' U)).appTop ≫
        ((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS D.X'.1).map (D.baseChangeChartMap hg' k))).appTop =
      ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS D.X.1).map k)).appTop ≫
        ((BigFppfOver.toScheme B S hS).map (D.baseChangeChartProjection hg' U')).appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ← Functor.map_comp,
      ← Functor.map_comp, D.toOver_map_baseChange_comp_projection hg' k]
  exact congrArg (fun m ↦ (CommRingCat.Hom.hom m) x) h2

/-- The pullback `B ⟶ 𝒪_{X'}(U ×_X X')` commutes with restriction. -/
theorem baseChangeChartRestrict_baseHom {U U' : SmallEtale B S hS D.X.1} (k : U' ⟶ U)
    (b : baseChartRing B S hS D.Y' V₀') :
    D.baseChangeChartRestrict hg' k (D.baseChangeChartBaseHom hg' V₀' U b) =
      D.baseChangeChartBaseHom hg' V₀' U' b := by
  have h2 : ((BigFppfOver.toScheme B S hS).map
          (baseChartHom B S hS D.f' V₀' (D.baseChangeChart hg' U))).appTop ≫
        ((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS D.X'.1).map (D.baseChangeChartMap hg' k))).appTop =
      ((BigFppfOver.toScheme B S hS).map
        (baseChartHom B S hS D.f' V₀' (D.baseChangeChart hg' U'))).appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Functor.map_comp,
      toOver_map_comp_baseChartHom B S hS D.f' V₀' (D.baseChangeChartMap hg' k)]
  exact congrArg (fun m ↦ (CommRingCat.Hom.hom m) b) h2

/-- The map `𝒪_X(U) ⊗_A B ⟶ 𝒪_{X'}(U ×_X X')` is natural in `U`. -/
theorem baseChangeChartRestrict_chartRingTensorHom {U U' : SmallEtale B S hS D.X.1} (k : U' ⟶ U)
    (c : chartRing B S hS D.X.1 D.X.2 U) (b : baseChartRing B S hS D.Y' V₀') :
    letI := D.chartBaseAlgebra V₀ U
    letI := D.chartBaseAlgebra V₀ U'
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    D.baseChangeChartRestrict hg' k
        (D.chartRingTensorHom hg' V₀ V₀' U (c ⊗ₜ[baseChartRing B S hS D.Y V₀] b)) =
      D.chartRingTensorHom hg' V₀ V₀' U'
        (chartRestrict (hF := D.X.2) k c ⊗ₜ[baseChartRing B S hS D.Y V₀] b) := by
  let := D.chartBaseAlgebra V₀ U
  let := D.chartBaseAlgebra V₀ U'
  let := baseChartAlgebra B S hS D.g V₀ V₀'
  let := D.chartBaseChangeChartAlgebra hg' U
  let := D.chartBaseChangeChartAlgebra hg' U'
  change D.baseChangeChartRestrict hg' k (c • D.baseChangeChartBaseHom hg' V₀' U b) =
    chartRestrict (hF := D.X.2) k c • D.baseChangeChartBaseHom hg' V₀' U' b
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, D.baseChangeChartRestrict_baseHom hg' V₀' k b,
    D.baseChangeChartRestrict_algebraMap hg' k c]

/-- The section `(g')^* s` over `U ×_X X'` of a section `s` of `𝓕` over `U`. -/
def unitSection (s : D.F.val.obj (op U)) :
    ((modulePullback B S hS D.g').obj D.F).val.obj (op (D.baseChangeChart hg' U)) :=
  modulePullbackChartSection B S hS D.g' D.F (D.baseChangeChartDiagram hg' U) s

/-- The sections `(g')^* s` are compatible with restriction. -/
theorem map_unitSection {U U' : SmallEtale B S hS D.X.1} (k : U' ⟶ U)
    (s : D.F.val.obj (op U)) :
    ((modulePullback B S hS D.g').obj D.F).val.map (D.baseChangeChartMap hg' k).op
        (D.unitSection hg' U s) =
      D.unitSection hg' U' (D.F.val.map k.op s) :=
  ((modulePullbackChartFMap_app B S hS D.g' D.F (D.baseChangeChartDiagram hg' U')
        (D.F.val.map k.op s)).symm.trans
    (((modulePullbackChartFMap B S hS D.g' D.F).naturality
        (D.baseChangeChartDiagram hg' U) (D.baseChangeChartDiagram hg' U')
        (D.baseChangeChartMap hg' k) k
        (D.toOver_map_baseChange_comp_projection hg' k) s).trans
      (congrArg (((modulePullback B S hS D.g').obj D.F).val.map
          (D.baseChangeChartMap hg' k).op)
        (modulePullbackChartFMap_app B S hS D.g' D.F
          (D.baseChangeChartDiagram hg' U) s)))).symm

/-- The ring `B` as an `A`-module. -/
def baseModule : ModuleCat.{u} (baseChartRing B S hS D.Y V₀) :=
  letI := baseChartAlgebra B S hS D.g V₀ V₀'
  ModuleCat.of (baseChartRing B S hS D.Y V₀) (baseChartRing B S hS D.Y' V₀')

/-- The map `pushforwardTensorAppLinear` commutes with restriction on the elements `s ⊗ (c ⊗ b)`. -/
theorem pushforwardTensorAppLinear_naturality_tmul {U U' : SmallEtale B S hS D.X.1} (k : U' ⟶ U)
    (s : D.F.val.obj (op U)) (c : chartRing B S hS D.X.1 D.X.2 U)
    (b : baseChartRing B S hS D.Y' V₀') :
    letI := D.chartBaseAlgebra V₀ U
    letI := D.chartBaseAlgebra V₀ U'
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    ((modulePullback B S hS D.g').obj D.F).val.map (D.baseChangeChartMap hg' k).op
        (D.pushforwardTensorAppLinear hg' V₀ V₀' U
          (s ⊗ₜ[chartRing B S hS D.X.1 D.X.2 U] (c ⊗ₜ[baseChartRing B S hS D.Y V₀] b))) =
      D.pushforwardTensorAppLinear hg' V₀ V₀' U'
        (D.F.val.map k.op s ⊗ₜ[chartRing B S hS D.X.1 D.X.2 U']
          (chartRestrict (hF := D.X.2) k c ⊗ₜ[baseChartRing B S hS D.Y V₀] b)) := by
  let := D.chartBaseAlgebra V₀ U
  let := D.chartBaseAlgebra V₀ U'
  let := baseChartAlgebra B S hS D.g V₀ V₀'
  let := D.chartBaseChangeChartAlgebra hg' U
  let := D.chartBaseChangeChartAlgebra hg' U'
  let := D.pushforwardSectionsModule hg' U
  let := D.pushforwardSectionsModule hg' U'
  change ((modulePullback B S hS D.g').obj D.F).val.map (D.baseChangeChartMap hg' k).op
      (D.chartRingTensorHom hg' V₀ V₀' U (c ⊗ₜ[baseChartRing B S hS D.Y V₀] b) •
        D.unitSection hg' U s) =
    D.chartRingTensorHom hg' V₀ V₀' U'
        (chartRestrict (hF := D.X.2) k c ⊗ₜ[baseChartRing B S hS D.Y V₀] b) •
      D.unitSection hg' U' (D.F.val.map k.op s)
  refine Eq.trans (PresheafOfModules.map_smul
    (M := ((modulePullback B S hS D.g').obj D.F).val) (D.baseChangeChartMap hg' k).op
    (D.chartRingTensorHom hg' V₀ V₀' U (c ⊗ₜ[baseChartRing B S hS D.Y V₀] b))
    (D.unitSection hg' U s)) ?_
  rw [D.map_unitSection hg' k s,
    ← D.baseChangeChartRestrict_chartRingTensorHom hg' V₀ V₀' k c b]
  rfl

section Comparison

/-- The module `g'_* (g')^* 𝓕`. -/
abbrev pushforwardPulledBack : Modules.{u, u} B S hS D.X.1 D.X.2 :=
  (smallBaseChangeModulePushforward B S hS D.g' hg').obj D.pulledBack

/-- The presheaf `U ↦ 𝓕(U) ⊗ (𝒪_X(U) ⊗_A B)`, with sheafification `𝓕 ⊗_A B`. -/
abbrev tensorPresheaf : PresheafOfModules
    (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf
      (structureSheaf B S hS D.X.1 D.X.2).obj) :=
  (DCAG.TensorByBaseModule.tensorByBaseModulePresheafOfHom
    (baseChartRing B S hS D.Y V₀) (SmallEtale.topology B S hS D.X.1)
    (structureSheaf B S hS D.X.1 D.X.2) D.F
    (geometricCoefficientMap B S hS D.f V₀)).obj (D.baseModule V₀ V₀')

/-- The presheaf of modules of `g'_* (g')^* 𝓕`. -/
abbrev pushforwardPresheaf : PresheafOfModules
    (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf
      (structureSheaf B S hS D.X.1 D.X.2).obj) :=
  (PresheafOfModules.restrictScalars
      (𝟙 (DCAG.TensorByBaseModule.ringSheaf (SmallEtale.topology B S hS D.X.1)
        (structureSheaf B S hS D.X.1 D.X.2)).obj)).obj
    ((SheafOfModules.forget _).obj (D.pushforwardPulledBack hg'))

/-- The map `pushforwardTensorAppLinear` as a morphism of modules. -/
def pushforwardTensorApp (W : (SmallEtale B S hS D.X.1)ᵒᵖ) :
    (D.tensorPresheaf V₀ V₀').obj W ⟶ (D.pushforwardPresheaf hg').obj W :=
  ModuleCat.ofHom (D.pushforwardTensorAppLinear hg' V₀ V₀' W.unop)

/-- The morphisms `pushforwardTensorApp` commute with restriction on the elements `s ⊗ (c ⊗ b)`. -/
theorem pushforwardTensorApp_naturality_tmul_tmul {W W' : (SmallEtale B S hS D.X.1)ᵒᵖ}
    (h : W ⟶ W') (s : D.F.val.obj W)
    (c : (structureSheaf B S hS D.X.1 D.X.2).obj.obj W) (b : D.baseModule V₀ V₀') :
    letI := ((geometricCoefficientMap B S hS D.f V₀).app W).hom.toAlgebra
    ((D.tensorPresheaf V₀ V₀').map h ≫
          (ModuleCat.restrictScalars
              ((DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf
                (structureSheaf B S hS D.X.1 D.X.2).obj).map h).hom).map
            (D.pushforwardTensorApp hg' V₀ V₀' W')).hom (s ⊗ₜ (c ⊗ₜ b)) =
      (D.pushforwardTensorApp hg' V₀ V₀' W ≫ (D.pushforwardPresheaf hg').map h).hom
        (s ⊗ₜ (c ⊗ₜ b)) :=
  (D.pushforwardTensorAppLinear_naturality_tmul hg' V₀ V₀' h.unop s c b).symm

/-- The morphisms `pushforwardTensorApp` commute with restriction on the elements `s ⊗ n`. -/
theorem pushforwardTensorApp_naturality_tmul {W W' : (SmallEtale B S hS D.X.1)ᵒᵖ} (h : W ⟶ W')
    (s : D.F.val.obj W)
    (n : ((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings
        (geometricCoefficientMap B S hS D.f V₀)).obj
      ((DCAG.TensorByBaseModule.constantModulePresheaf
        (baseChartRing B S hS D.Y V₀)).obj (D.baseModule V₀ V₀'))).obj W) :
    ((D.tensorPresheaf V₀ V₀').map h ≫
          (ModuleCat.restrictScalars
              ((DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf
                (structureSheaf B S hS D.X.1 D.X.2).obj).map h).hom).map
            (D.pushforwardTensorApp hg' V₀ V₀' W')).hom (s ⊗ₜ n) =
      (D.pushforwardTensorApp hg' V₀ V₀' W ≫ (D.pushforwardPresheaf hg').map h).hom
        (s ⊗ₜ n) := by
  let := ((geometricCoefficientMap B S hS D.f V₀).app W).hom.toAlgebra
  let : Module (((structureSheaf B S hS D.X.1 D.X.2).obj ⋙
        forget₂ CommRingCat.{u} RingCat.{u}).obj W) (D.F.val.obj W) :=
    (D.F.val.obj W).isModule
  let : Module ((DCAG.TensorByBaseModule.constantRingPresheaf
        (C := SmallEtale B S hS D.X.1) (baseChartRing B S hS D.Y V₀)).obj W)
      (((DCAG.TensorByBaseModule.constantModulePresheaf
        (baseChartRing B S hS D.Y V₀)).obj (D.baseModule V₀ V₀')).obj W) :=
    (((DCAG.TensorByBaseModule.constantModulePresheaf
      (baseChartRing B S hS D.Y V₀)).obj (D.baseModule V₀ V₀')).obj W).isModule
  let : Module (((structureSheaf B S hS D.X.1 D.X.2).obj ⋙
        forget₂ CommRingCat.{u} RingCat.{u}).obj W)
      ((structureSheaf B S hS D.X.1 D.X.2).obj.obj W ⊗[
          (DCAG.TensorByBaseModule.constantRingPresheaf
            (C := SmallEtale B S hS D.X.1) (baseChartRing B S hS D.Y V₀)).obj W]
        (((DCAG.TensorByBaseModule.constantModulePresheaf
          (baseChartRing B S hS D.Y V₀)).obj (D.baseModule V₀ V₀')).obj W)) :=
    (((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings
        (geometricCoefficientMap B S hS D.f V₀)).obj
      ((DCAG.TensorByBaseModule.constantModulePresheaf
        (baseChartRing B S hS D.Y V₀)).obj (D.baseModule V₀ V₀'))).obj W).isModule
  induction n using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact ((congrArg _ (TensorProduct.tmul_add (R := ((structureSheaf B S hS D.X.1 D.X.2).obj ⋙
        forget₂ CommRingCat.{u} RingCat.{u}).obj W) s x y)).trans (map_add _ _ _)).trans
      ((congrArg₂ (· + ·) hx hy).trans
        (((congrArg _ (TensorProduct.tmul_add (R := ((structureSheaf B S hS D.X.1 D.X.2).obj ⋙
          forget₂ CommRingCat.{u} RingCat.{u}).obj W) s x y)).trans (map_add _ _ _)).symm))
  | tmul c b => exact D.pushforwardTensorApp_naturality_tmul_tmul hg' V₀ V₀' h s c b

/-- The morphisms `pushforwardTensorApp` commute with restriction. -/
theorem pushforwardTensorApp_naturality {W W' : (SmallEtale B S hS D.X.1)ᵒᵖ} (h : W ⟶ W') :
    (D.tensorPresheaf V₀ V₀').map h ≫
        (ModuleCat.restrictScalars
            ((DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf
              (structureSheaf B S hS D.X.1 D.X.2).obj).map h).hom).map
          (D.pushforwardTensorApp hg' V₀ V₀' W') =
      D.pushforwardTensorApp hg' V₀ V₀' W ≫ (D.pushforwardPresheaf hg').map h := by
  exact ModuleCat.hom_ext (TensorProduct.ext' fun s n ↦
    D.pushforwardTensorApp_naturality_tmul hg' V₀ V₀' h s n)

/-- The morphism of presheaves from `U ↦ 𝓕(U) ⊗ (𝒪_X(U) ⊗_A B)` to `g'_* (g')^* 𝓕`. -/
def pushforwardTensorComparison :
    D.tensorPresheaf V₀ V₀' ⟶ D.pushforwardPresheaf hg' where
  app W := D.pushforwardTensorApp hg' V₀ V₀' W
  naturality {_ _} h := D.pushforwardTensorApp_naturality hg' V₀ V₀' h

/-- The isomorphism `𝓕 ⊗_A B ≅ g'_* (g')^* 𝓕` for a quasi-coherent `𝓕` and affine bases, for
`geometricCoefficientMap`. -/
def pushforwardTensorIso [IsAffine (chartScheme V₀)] [IsAffine (chartScheme V₀')] :
    (DCAG.TensorByBaseModule.tensorByBaseModuleOfHom
        (baseChartRing B S hS D.Y V₀) (SmallEtale.topology B S hS D.X.1)
        (structureSheaf B S hS D.X.1 D.X.2) D.F
        (geometricCoefficientMap B S hS D.f V₀)).obj (D.baseModule V₀ V₀') ≅
      D.pushforwardPulledBack hg' :=
  DCAG.TensorByBaseModule.tensorByBaseModuleIsoOfBijectiveAppOfHom
    (baseChartRing B S hS D.Y V₀) (SmallEtale.topology B S hS D.X.1)
    (structureSheaf B S hS D.X.1 D.X.2) D.F (geometricCoefficientMap B S hS D.f V₀)
    (D.baseModule V₀ V₀') (D.pushforwardPulledBack hg')
    (D.pushforwardTensorComparison hg' V₀ V₀')
    (fun W ↦ IsAffine ((SmallEtale.toOver B S hS D.X.1 ⋙ BigFppfOver.toScheme B S hS).obj W))
    (fun V ↦ SmallEtale.generate_affineChartPresieve_mem B S hS D.X.1 V)
    (fun W hW ↦ by
      have : IsAffine (chartScheme W) := hW
      exact D.bijective_pushforwardTensorAppLinear hg' V₀ V₀' W)

/-- The isomorphism `𝓕 ⊗_A B ≅ g'_* (g')^* 𝓕` for a quasi-coherent `𝓕` and affine bases, for the
functor `tensorByBaseChartModule`. -/
def pushforwardTensorChartIso (hV₀ : IsTerminal V₀) [IsAffine (chartScheme V₀)]
    [IsAffine (chartScheme V₀')] :
    (tensorByBaseChartModule B S hS D.f hV₀ D.F).obj (D.baseModule V₀ V₀') ≅
      D.pushforwardPulledBack hg' :=
  eqToIso (congrArg (fun θ ↦ (DCAG.TensorByBaseModule.tensorByBaseModuleOfHom
      (baseChartRing B S hS D.Y V₀) (SmallEtale.topology B S hS D.X.1)
      (structureSheaf B S hS D.X.1 D.X.2) D.F θ).obj (D.baseModule V₀ V₀'))
    (baseChartCoefficientMap_eq B S hS D.f hV₀)) ≪≫ D.pushforwardTensorIso hg' V₀ V₀'

end Comparison

end BaseChangeDiagram

end AlgebraicGeometry.Space
