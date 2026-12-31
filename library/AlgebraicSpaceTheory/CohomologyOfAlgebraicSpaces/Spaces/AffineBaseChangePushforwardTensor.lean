/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineBaseChangePushforwardTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineBaseChangeModuleOfAction
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyFlatTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartDiagramBaseChangeComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineBijective
public import Preliminaries.CommutativeAlgebra.PushoutTensor
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsRightExact
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSourceModuleFMapCompDischarge

/-!
# The direct image of an inverse image along an affine base change

Let `q : W ⟶ V` be a morphism of affine schemes, `A = Γ(V)`, `R = Γ(W)`, and `X' = X ×_V W` with the
projections `pr : X' ⟶ X` and `pr' : X' ⟶ W`. For a quasi-coherent module `ℱ` on `X` the abelian
sheaves `ℱ ⊗_A R` and `pr_* pr^* ℱ` are isomorphic, compatibly with the actions of `R`.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open DCAG.Cohomology.SiteModules

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {V W : BigFppfOver B S hS} {X X' : AlgebraicSpaces B S hS}

/-- The ring `R = Γ(W)` as a module over `A = Γ(V)`. -/
def baseChangeTensorModule (q : W ⟶ V) :
    ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) :=
  letI := ((BigFppfOver.toScheme B S hS).map q).appTop.hom.toAlgebra
  ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)

/-- The pullback of functions along `p : X ⟶ V`, with values in the ring of global sections of
`𝒪_X`. -/
def baseFunctionsToGlobalSections (p : X ⟶ schemeSpace V) :
    Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) →+*
      GlobalSectionRing
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) :=
  pullbackToGlobalFunctions B S hS X V p

variable (p : X ⟶ schemeSpace V) (q : W ⟶ V) (pr' : X' ⟶ schemeSpace W) {pr : X' ⟶ X}
  (sq : IsPullback pr' pr (schemeSpaceMap q) p)
  (hrep : yoneda.relativelyRepresentable pr.hom) (F : Modules.{u, u} B S hS X.1 X.2)

/-- Two additive maps on a tensor product are equal if they agree on the `x ⊗ y`. -/
private theorem tensorProduct_addMonoidHom_ext {R M N P : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module R N]
    {f g : M ⊗[R] N →+ P} (h : ∀ x y, f (x ⊗ₜ[R] y) = g (x ⊗ₜ[R] y)) (z : M ⊗[R] N) :
    f z = g z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact h x y
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The sections `pr^* x` over the charts `U ×_X X'` are natural in `U`. -/
theorem modulePullbackChartSection_baseChangeChart_naturality {U₁ U₂ : SmallEtale B S hS X.1}
    (g : U₁ ⟶ U₂) (s : F.val.obj (op U₂)) :
    modulePullbackChartSection B S hS pr F (baseChangeChartDiagram B S hS pr hrep U₁)
        (F.val.map g.op s) = ((modulePullback B S hS pr).obj F).val.map
        ((smallBaseChange B S hS pr hrep).map g).op
        (modulePullbackChartSection B S hS pr F (baseChangeChartDiagram B S hS pr hrep U₂) s) := by
  have h := (modulePullbackChartFMap B S hS pr F).naturality
    (baseChangeChartDiagram B S hS pr hrep U₂) (baseChangeChartDiagram B S hS pr hrep U₁)
    ((smallBaseChange B S hS pr hrep).map g) g (smallBaseChange_map_snd B S hS pr hrep g) s
  exact (modulePullbackChartFMap_app B S hS pr F (baseChangeChartDiagram B S hS pr hrep U₁)
      (F.val.map g.op s)).symm.trans
      (h.trans (congrArg (((modulePullback B S hS pr).obj F).val.map
        ((smallBaseChange B S hS pr hrep).map g).op).hom
        (modulePullbackChartFMap_app B S hS pr F (baseChangeChartDiagram B S hS pr hrep U₂) s)))

/-- The restriction to a chart `U` of the pullback of functions along `p : X ⟶ V`. -/
abbrev chartFunctionOfBase (U : SmallEtale B S hS X.1) :
    Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) →+* chartRing B S hS X.1 X.2 U :=
  chartRingHomOfGlobal B S hS X (baseFunctionsToGlobalSections B S hS p) (op U)

include sq in
/-- For `a ∈ Γ(V)`, the restriction of `p^♯ a` to `U ×_X X'` is `pr'^♯ (q^♯ a)`. -/
theorem chartDiagramRestrict_pullbackToGlobalFunctions (U : SmallEtale B S hS X.1)
    (a : Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    chartDiagramRestrict B S hS pr (baseChangeChartDiagram B S hS pr hrep U)
        (chartFunctionOfBase B S hS p U a) =
      (pullbackFunction B S hS pr' (((BigFppfOver.toScheme B S hS).map q).appTop a)).1
        (op (baseChangeChart B S hS pr hrep U)) := by
  have h := congrArg (fun f ↦ ((BigFppfOver.toScheme B S hS).map f).appTop a)
    (preimage_comp_eq_of_isPullback B S hS p q sq hrep U)
  simp only [Functor.map_comp, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
  exact h

/-! ### The comparison of presheaves -/

/-- The restriction to `U ×_X X'` of the pullback of functions along `pr' : X' ⟶ W`. -/
abbrev baseChangeChartFunction (U : SmallEtale B S hS X.1) :
    Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) →+*
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X'.1 X'.2).O).obj.obj
        (op (baseChangeChart B S hS pr hrep U)) :=
  (globalSectionEval _ (op (baseChangeChart B S hS pr hrep U))).comp
    (pullbackToGlobalFunctions B S hS X' W pr')

/-- The map `x ↦ pr^* x` from the sections of `F` over `U` to those of `pr^* F` over `U ×_X X'`. -/
def baseChangeChartSection (U : SmallEtale B S hS X.1) :
    F.val.obj (op U) →+
      ((modulePullback B S hS pr).obj F).val.obj (op (baseChangeChart B S hS pr hrep U)) where
  toFun := modulePullbackChartSection B S hS pr F (baseChangeChartDiagram B S hS pr hrep U)
  map_zero' := by
    have h := modulePullbackChartSection_add B S hS pr F (baseChangeChartDiagram B S hS pr hrep U)
      0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  map_add' := modulePullbackChartSection_add B S hS pr F (baseChangeChartDiagram B S hS pr hrep U)

/-- The biadditive map `(x, r) ↦ pr'^♯ r · pr^* x`. -/
def sectionsTensorToPushforwardPullbackPairing (U : SmallEtale B S hS X.1) :
    F.val.obj (op U) →+ Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) →+
      ((modulePullback B S hS pr).obj F).val.obj (op (baseChangeChart B S hS pr hrep U)) :=
  AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk'
      (fun r ↦ baseChangeChartFunction B S hS pr' hrep U r •
        baseChangeChartSection B S hS hrep F U x)
      (fun r r' ↦ by simp only [map_add, add_smul]))
    (fun x y ↦ AddMonoidHom.ext fun r ↦ by
      simp only [map_add, smul_add, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply])

include sq in
/-- The map `pr^*` takes multiplication by `p^♯ a` to multiplication by `pr'^♯ (q^♯ a)`. -/
theorem baseChangeChartSection_smul (U : SmallEtale B S hS X.1)
    (a : Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) (x : F.val.obj (op U)) :
    baseChangeChartSection B S hS hrep F U
        (chartFunctionOfBase B S hS p U a • x) =
      baseChangeChartFunction B S hS pr' hrep U (((BigFppfOver.toScheme B S hS).map q).appTop a) •
        baseChangeChartSection B S hS hrep F U x := by
  have e := modulePullbackChartSection_smul B S hS pr F (baseChangeChartDiagram B S hS pr hrep U)
    (chartFunctionOfBase B S hS p U a) x
  rw [chartDiagramRestrict_pullbackToGlobalFunctions B S hS p q pr' sq hrep U a] at e
  exact e

include sq in
/-- The pairing `(x, r) ↦ pr'^♯ r · pr^* x` is balanced over `A`. -/
theorem sectionsTensorToPushforwardPullbackPairing_smul (U : SmallEtale B S hS X.1)
    (a : Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) (x : F.val.obj (op U))
    (r : baseChangeTensorModule B S hS q) :
    sectionsTensorToPushforwardPullbackPairing B S hS pr' hrep F U
        (chartFunctionOfBase B S hS p U a • x) r =
      sectionsTensorToPushforwardPullbackPairing B S hS pr' hrep F U x (a • r) := by
  have h2 : baseChangeChartFunction B S hS pr' hrep U
      (a • r : baseChangeTensorModule B S hS q) =
      baseChangeChartFunction B S hS pr' hrep U (((BigFppfOver.toScheme B S hS).map q).appTop a) *
        baseChangeChartFunction B S hS pr' hrep U r :=
    map_mul _ _ _
  change baseChangeChartFunction B S hS pr' hrep U r •
      baseChangeChartSection B S hS hrep F U (chartFunctionOfBase B S hS p U a • x) =
    baseChangeChartFunction B S hS pr' hrep U (a • r : baseChangeTensorModule B S hS q) •
      baseChangeChartSection B S hS hrep F U x
  rw [baseChangeChartSection_smul B S hS p q pr' sq hrep F U a x, h2, smul_smul, mul_comm]

include sq in
/-- The map `ℱ(U) ⊗_A R ⟶ (pr^* ℱ)(U ×_X X')` with `x ⊗ r ↦ pr'^♯ r · pr^* x`. -/
def sectionsTensorToPushforwardPullbackApp (U : SmallEtale B S hS X.1) :
    ((moduleSectionsOverRing B S hS X (baseFunctionsToGlobalSections B S hS p) F).obj (op U)) ⊗[
        Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)] (baseChangeTensorModule B S hS q) →+
      ((modulePullback B S hS pr).obj F).val.obj (op (baseChangeChart B S hS pr hrep U)) :=
  TensorProduct.liftAddHom (sectionsTensorToPushforwardPullbackPairing B S hS pr' hrep F U)
    (fun a x r ↦ sectionsTensorToPushforwardPullbackPairing_smul B S hS p q pr' sq hrep F U a x r)

/-- The map `sectionsTensorToPushforwardPullbackApp` takes `x ⊗ r` to `pr'^♯ r · pr^* x`. -/
theorem sectionsTensorToPushforwardPullbackApp_tmul (U : SmallEtale B S hS X.1)
    (x : (moduleSectionsOverRing B S hS X (baseFunctionsToGlobalSections B S hS p) F).obj (op U))
    (r : baseChangeTensorModule B S hS q) :
    sectionsTensorToPushforwardPullbackApp B S hS p q pr' sq hrep F U (x ⊗ₜ r) =
      baseChangeChartFunction B S hS pr' hrep U r • baseChangeChartSection B S hS hrep F U x :=
  rfl

/-- The functions `pr'^♯ r` on the charts `U ×_X X'` are natural in `U`. -/
theorem baseChangeChartFunction_naturality {U₁ U₂ : SmallEtale B S hS X.1} (g : U₁ ⟶ U₂)
    (r : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)) :
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X'.1 X'.2).O).obj.map
        ((smallBaseChange B S hS pr hrep).map g).op (baseChangeChartFunction B S hS pr' hrep U₂ r) =
      baseChangeChartFunction B S hS pr' hrep U₁ r :=
  (pullbackToGlobalFunctions B S hS X' W pr' r).2 ((smallBaseChange B S hS pr hrep).map g).op

/-- The map `ℱ(U) ⊗_A R ⟶ (pr^* ℱ)(U ×_X X')` is natural in `U`. -/
theorem sectionsTensorToPushforwardPullbackApp_naturality {U₁ U₂ : SmallEtale B S hS X.1}
    (g : U₁ ⟶ U₂)
    (z : (moduleSectionsOverRing B S hS X (baseFunctionsToGlobalSections B S hS p) F).obj (op U₂)
      ⊗[Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)] (baseChangeTensorModule B S hS q)) :
    sectionsTensorToPushforwardPullbackApp B S hS p q pr' sq hrep F U₁
        (LinearMap.rTensor (baseChangeTensorModule B S hS q)
          ((moduleSectionsOverRing B S hS X (baseFunctionsToGlobalSections B S hS p) F).map
            g.op).hom z) =
      ((modulePullback B S hS pr).obj F).val.map ((smallBaseChange B S hS pr hrep).map g).op
        (sectionsTensorToPushforwardPullbackApp B S hS p q pr' sq hrep F U₂ z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    exact (((modulePullback B S hS pr).obj F).val.map
      ((smallBaseChange B S hS pr hrep).map g).op).hom.map_add _ _ |>.symm
  | tmul x r =>
    rw [LinearMap.rTensor_tmul, sectionsTensorToPushforwardPullbackApp_tmul,
      sectionsTensorToPushforwardPullbackApp_tmul]
    refine Eq.trans ?_ (((modulePullback B S hS pr).obj F).val.map_smul
      ((smallBaseChange B S hS pr hrep).map g).op _ _).symm
    exact congrArg₂ (· • ·) (baseChangeChartFunction_naturality B S hS pr' hrep g r).symm
      (modulePullbackChartSection_baseChangeChart_naturality B S hS hrep F g x)

/-- The morphism `ℱ ⊗_A R ⟶ pr_* pr^* ℱ` of presheaves of abelian groups with
`x ⊗ r ↦ pr'^♯ r · pr^* x`. -/
def sectionsTensorToPushforwardPullback :
    (moduleSectionsOverRing B S hS X (baseFunctionsToGlobalSections B S hS p) F ⋙
        (MonoidalCategory.tensoringRight
          (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V, ⊤))).obj
          (baseChangeTensorModule B S hS q)) ⋙
      forget₂ (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) AddCommGrpCat.{u} ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶
    ((moduleToAbelianSheaf B S hS X).obj ((smallBaseChangeModulePushforward B S hS pr hrep).obj
      ((modulePullback B S hS pr).obj F))).obj where
  app U := AddCommGrpCat.uliftFunctor.{u + 1, u}.map
    (AddCommGrpCat.ofHom (sectionsTensorToPushforwardPullbackApp B S hS p q pr' sq hrep F U.unop))
  naturality {U₁ U₂} f := by
    ext ⟨z⟩
    exact congrArg ULift.up
      (sectionsTensorToPushforwardPullbackApp_naturality B S hS p q pr' sq hrep F f.unop z)

section Algebra

/-- Let `B' = B ⊗_A A'`, let `M` be a `B`-module and `P ≅ B' ⊗_B M`. Then `x ⊗ r ↦ r · (1 ⊗ x)` is a
bijection `M ⊗_A A' ≅ P`. -/
private theorem bijective_of_isPushout {A A' B B' : CommRingCat.{u}} {a : A ⟶ A'} {b : A ⟶ B}
    {c : A' ⟶ B'} {d : B ⟶ B'} (h : IsPushout a b c d) (M : Type u) [AddCommGroup M] [Module B M]
    {P : Type*} [AddCommGroup P] [Module B' P] :
    letI := a.hom.toAlgebra
    letI := d.hom.toAlgebra
    letI := Module.compHom M b.hom
    ∀ (bc : B' ⊗[B] M →ₗ[B'] P) (_ : Function.Bijective bc) (f : M ⊗[A] A' →+ P)
      (_ : ∀ x r, f (x ⊗ₜ r) = c.hom r • bc (1 ⊗ₜ x)), Function.Bijective f := by
  let := a.hom.toAlgebra
  let := b.hom.toAlgebra
  let := c.hom.toAlgebra
  let := d.hom.toAlgebra
  let := Module.compHom M b.hom
  let : Algebra A B' := (b ≫ d).hom.toAlgebra
  have : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A A' B' :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (ConcreteCategory.congr_hom h.w x).symm
  have : Algebra.IsPushout A A' B B' := CommRingCat.isPushout_iff_isPushout.1 h
  have : Algebra.IsPushout A B A' B' := Algebra.IsPushout.symm inferInstance
  have : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  intro bc hbc f hf
  have hfun : f = (bc.toAddMonoidHom.comp
      (DCAG.Algebra.PushoutBaseChange.tensorMap A B A' B' M).toAddMonoidHom).comp
        (TensorProduct.comm A M A').toAddMonoidHom :=
    DFunLike.ext _ _ (tensorProduct_addMonoidHom_ext fun x r ↦ by
      refine (hf x r).trans ((bc.map_smul _ _).symm.trans (congrArg bc ?_))
      refine Eq.trans ?_ (DCAG.Algebra.PushoutBaseChange.tensorMap_tmul r x).symm
      exact (TensorProduct.smul_tmul' (c.hom r) (1 : B') x).trans
        (congrArg (· ⊗ₜ x) (mul_one (c.hom r))))
  rw [hfun]
  exact hbc.comp (DCAG.Algebra.PushoutBaseChange.bijective_tensorMap.comp
    (TensorProduct.comm A M A').bijective)

end Algebra

section Bijective

variable [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj W)]

include sq in
/-- The map `ℱ(U) ⊗_A R ⟶ (pr^* ℱ)(U ×_X X')` is bijective for an affine chart `U` and a
quasi-coherent `ℱ`. -/
theorem bijective_sectionsTensorToPushforwardPullbackApp (hF : F.IsQuasicoherentOnSite)
    (U : SmallEtale B S hS X.1)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U)) :
    Function.Bijective (sectionsTensorToPushforwardPullbackApp B S hS p q pr' sq hrep F U) := by
  have hU' := isAffine_smallBaseChange_obj B S hS pr hrep
    (IsAffineHom.of_isPullback (AlgebraicSpaces.isPullback_hom _ _ _ sq)
      (isAffineHom_yoneda_map B S hS q)) U hU
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) := hU
  let d := baseChangeChartDiagram B S hS pr hrep U
  let : Module Γ((BigFppfOver.toScheme B S hS).obj U.1.left, ⊤) (F.val.obj (op U)) :=
    (F.val.obj (op U)).isModule
  let : Module Γ((BigFppfOver.toScheme B S hS).obj (hrep.pullback U.1.hom), ⊤)
      (((modulePullback B S hS pr).obj F).val.obj (op d.U)) :=
    (((modulePullback B S hS pr).obj F).val.obj (op d.U)).isModule
  refine bijective_of_isPushout (isPushout_appTop_of_isPullback
    ((isPullback_smallBaseChange_of_isPullback B S hS p q sq hrep U).map
      (BigFppfOver.toScheme B S hS))) (F.val.obj (op U))
    (modulePullbackChartBaseChange B S hS pr F d)
    (bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite B S hS pr F hF d hU' hU)
    (sectionsTensorToPushforwardPullbackApp B S hS p q pr' sq hrep F U) fun x r ↦ ?_
  exact congrArg (fun y : ((modulePullback B S hS pr).obj F).val.obj
      (op (baseChangeChart B S hS pr hrep U)) ↦
    baseChangeChartFunction B S hS pr' hrep U r • y)
      ((modulePullbackChartBaseChange_tmul B S hS pr F d 1 x).trans
    (one_smul _ _)).symm

end Bijective

/-! ### The action of `A` on `ℱ ⊗_A A` -/

/-- Multiplication by `a` on the second factor of `M ⊗_R R` is multiplication by `a` on `M`. -/
theorem rid_lTensor_toSpanSingleton {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] (a : R) (z : M ⊗[R] R) :
    TensorProduct.rid R M (LinearMap.lTensor M (LinearMap.toSpanSingleton R R a) z) =
      a • TensorProduct.rid R M z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul x b =>
    simp only [LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply, TensorProduct.rid_tmul,
      smul_eq_mul, mul_smul]
    exact smul_comm b a x

/-- The isomorphism `ℱ ⊗_A A ≅ ℱ` takes multiplication by `a` on `A` to multiplication by `p^♯ a`.
-/
theorem sectionsTensorSheaf_map_toSpanSingleton_comp_unitIso_hom
    (a : Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) :
    (sectionsTensorSheaf B S hS X (baseFunctionsToGlobalSections B S hS p) F).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) a)) ≫
        (sectionsTensorSheafUnitIso B S hS X (baseFunctionsToGlobalSections B S hS p) F).hom =
      (sectionsTensorSheafUnitIso B S hS X (baseFunctionsToGlobalSections B S hS p) F).hom ≫
        (moduleToAbelianSheaf B S hS X).map
          (globalSmul _ (baseFunctionsToGlobalSections B S hS p a) F) := by
  let Φ := moduleSectionsOverRing B S hS X (baseFunctionsToGlobalSections B S hS p) F
  let G := forget₂ (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) AddCommGrpCat.{u} ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u}
  let e := Functor.isoWhiskerRight (Functor.isoWhiskerLeft Φ (MonoidalCategory.rightUnitorNatIso
      (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)))) G ≪≫
    NatIso.ofComponents (F := Φ ⋙ G) (G := ((moduleToAbelianSheaf B S hS X).obj F).obj)
      (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  have hw : Functor.whiskerRight (Functor.whiskerLeft Φ ((MonoidalCategory.tensoringRight
        (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V, ⊤))).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) a)))) G ≫ e.hom =
      e.hom ≫ ((moduleToAbelianSheaf B S hS X).map
        (globalSmul _ (baseFunctionsToGlobalSections B S hS p a) F)).hom := by
    ext U ⟨z⟩
    exact congrArg ULift.up (rid_lTensor_toSpanSingleton _ a z)
  exact presheafToSheaf_map_comp_counit_of_comp_eq _ _ _ _ hw

/-! ### The isomorphism of sheaves -/

include sq in
/-- The isomorphism `ℱ ⊗_A R ≅ pr_* pr^* ℱ` of sheaves of abelian groups, for a quasi-coherent `ℱ`.
-/
def sectionsTensorPushforwardPullbackIso [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W)] (hF : F.IsQuasicoherentOnSite) :
    (sectionsTensorSheaf B S hS X (baseFunctionsToGlobalSections B S hS p) F).obj
        (baseChangeTensorModule B S hS q) ≅
      (moduleToAbelianSheaf B S hS X).obj
        ((modulePushforward B S hS pr).obj ((modulePullback B S hS pr).obj F)) :=
  @asIso _ _ _ _ ((presheafToSheaf _ _).map
      (sectionsTensorToPushforwardPullback B S hS p q pr' sq hrep F))
    (SmallEtale.isIso_presheafToSheaf_map_of_bijective_app_of_isAffineChart B S hS X.1 X.2
      (sectionsTensorToPushforwardPullback B S hS p q pr' sq hrep F) fun U hU ↦
        ULift.up_bijective.comp
          ((bijective_sectionsTensorToPushforwardPullbackApp B S hS p q pr' sq hrep F hF U
            hU).comp ULift.down_bijective)) ≪≫
    asIso ((sheafificationAdjunction (SmallEtale.topology B S hS X.1)
          AddCommGrpCat.{u + 1}).counit.app
      ((moduleToAbelianSheaf B S hS X).obj ((smallBaseChangeModulePushforward B S hS pr hrep).obj
        ((modulePullback B S hS pr).obj F)))) ≪≫
    (moduleToAbelianSheaf B S hS X).mapIso
      ((modulePushforwardChartIso B S hS pr hrep).app ((modulePullback B S hS pr).obj F)).symm

/-- The isomorphism `ℱ ⊗_A R ≅ pr_* pr^* ℱ` is the sheafification of `x ⊗ r ↦ pr'^♯ r · pr^* x`. -/
theorem sectionsTensorPushforwardPullbackIso_hom [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W)] (hF : F.IsQuasicoherentOnSite) :
    (sectionsTensorPushforwardPullbackIso B S hS p q pr' sq hrep F hF).hom =
      (presheafToSheaf _ _).map (sectionsTensorToPushforwardPullback B S hS p q pr' sq hrep F) ≫
        (sheafificationAdjunction (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}).counit.app
            ((moduleToAbelianSheaf B S hS X).obj
              ((smallBaseChangeModulePushforward B S hS pr hrep).obj
                ((modulePullback B S hS pr).obj F))) ≫
          (moduleToAbelianSheaf B S hS X).map
            ((modulePushforwardChartIso B S hS pr hrep).inv.app
              ((modulePullback B S hS pr).obj F)) := by
  simp only [sectionsTensorPushforwardPullbackIso, Iso.trans_hom, asIso_hom]
  congr 2

/-! ### Compatibility with the action of `R` -/

/-- Multiplication by `r ∈ R` on the `A`-module `R`. -/
def baseChangeTensorModuleMul (r : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)) :
    baseChangeTensorModule B S hS q ⟶ baseChangeTensorModule B S hS q :=
  letI := ((BigFppfOver.toScheme B S hS).map q).appTop.hom.toAlgebra
  ModuleCat.ofHom (LinearMap.mulLeft Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) r)

/-- On sections, the map `ℱ ⊗_A R ⟶ pr_* pr^* ℱ` takes multiplication by `r` on `R` to
multiplication by `pr'^♯ r`. -/
theorem sectionsTensorToPushforwardPullbackApp_lTensor (U : SmallEtale B S hS X.1)
    (r : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤))
    (z : (moduleSectionsOverRing B S hS X (baseFunctionsToGlobalSections B S hS p) F).obj (op U)
      ⊗[Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)] (baseChangeTensorModule B S hS q)) :
    sectionsTensorToPushforwardPullbackApp B S hS p q pr' sq hrep F U
        (LinearMap.lTensor _ (baseChangeTensorModuleMul B S hS q r).hom z) =
      baseChangeChartFunction B S hS pr' hrep U r •
        sectionsTensorToPushforwardPullbackApp B S hS p q pr' sq hrep F U z := by
  refine tensorProduct_addMonoidHom_ext
    (f := (sectionsTensorToPushforwardPullbackApp B S hS p q pr' sq hrep F U).comp
      (LinearMap.lTensor _ (baseChangeTensorModuleMul B S hS q r).hom).toAddMonoidHom)
    (g := (DistribSMul.toAddMonoidHom _ (baseChangeChartFunction B S hS pr' hrep U r)).comp
      (sectionsTensorToPushforwardPullbackApp B S hS p q pr' sq hrep F U)) (fun x s ↦ ?_) z
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
    DistribSMul.toAddMonoidHom_apply]
  rw [LinearMap.lTensor_tmul, sectionsTensorToPushforwardPullbackApp_tmul,
    sectionsTensorToPushforwardPullbackApp_tmul, smul_smul]
  exact congrArg (· • baseChangeChartSection B S hS hrep F U x)
    (map_mul (baseChangeChartFunction B S hS pr' hrep U) r s)

/-- The morphism `ℱ ⊗_A R ⟶ pr_* pr^* ℱ` of presheaves takes multiplication by `r` on `R` to
multiplication by `pr'^♯ r`. -/
theorem sectionsTensorToPushforwardPullback_comp_smul
    (r : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)) :
    Functor.whiskerRight (Functor.whiskerLeft
        (moduleSectionsOverRing B S hS X (baseFunctionsToGlobalSections B S hS p) F)
        ((MonoidalCategory.tensoringRight
          (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V, ⊤))).map
          (baseChangeTensorModuleMul B S hS q r)))
        (forget₂ (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) AddCommGrpCat.{u} ⋙
          AddCommGrpCat.uliftFunctor.{u + 1, u}) ≫
        sectionsTensorToPushforwardPullback B S hS p q pr' sq hrep F =
      sectionsTensorToPushforwardPullback B S hS p q pr' sq hrep F ≫
        ((moduleToAbelianSheaf B S hS X).map ((smallBaseChangeModulePushforward B S hS pr hrep).map
          (globalSmul _ (pullbackFunction B S hS pr' r)
            ((modulePullback B S hS pr).obj F)))).hom := by
  ext U ⟨z⟩
  exact congrArg ULift.up
    (sectionsTensorToPushforwardPullbackApp_lTensor B S hS p q pr' sq hrep F U.unop r z)

include sq in
/-- The isomorphism `ℱ ⊗_A R ≅ pr_* pr^* ℱ` takes multiplication by `r` on `R` to multiplication by
`pr'^♯ r`. -/
theorem sectionsTensorPushforwardPullbackIso_hom_naturality
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W)] (hF : F.IsQuasicoherentOnSite)
    (r : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)) :
    (sectionsTensorSheaf B S hS X (baseFunctionsToGlobalSections B S hS p) F).map
        (baseChangeTensorModuleMul B S hS q r) ≫
        (sectionsTensorPushforwardPullbackIso B S hS p q pr' sq hrep F hF).hom =
      (sectionsTensorPushforwardPullbackIso B S hS p q pr' sq hrep F hF).hom ≫
        (moduleToAbelianSheaf B S hS X).map ((modulePushforward B S hS pr).map
          (globalSmul _ (pullbackFunction B S hS pr' r) ((modulePullback B S hS pr).obj F))) := by
  have hgen := presheafToSheaf_map_comp_counit_of_comp_eq
    (sectionsTensorToPushforwardPullback B S hS p q pr' sq hrep F)
    (sectionsTensorToPushforwardPullback B S hS p q pr' sq hrep F) _
    ((moduleToAbelianSheaf B S hS X).map ((smallBaseChangeModulePushforward B S hS pr hrep).map
      (globalSmul _ (pullbackFunction B S hS pr' r) ((modulePullback B S hS pr).obj F))))
    (sectionsTensorToPushforwardPullback_comp_smul B S hS p q pr' sq hrep F r)
  have h3 := ((moduleToAbelianSheaf B S hS X).map_comp _ _).symm.trans
    ((congrArg (moduleToAbelianSheaf B S hS X).map
      ((modulePushforwardChartIso B S hS pr hrep).inv.naturality
        (globalSmul _ (pullbackFunction B S hS pr' r) ((modulePullback B S hS pr).obj F)))).trans
      ((moduleToAbelianSheaf B S hS X).map_comp _ _))
  rw [sectionsTensorPushforwardPullbackIso_hom, ← Category.assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hgen).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h3).trans (Category.assoc _ _ _).symm)))

end AlgebraicGeometry.Space
