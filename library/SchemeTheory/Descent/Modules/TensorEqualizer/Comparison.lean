/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Modules/TensorEqualizer/Comparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.Module.Pushforward
public import SchemeTheory.Descent.Module.SplitEqualizer
public import SchemeTheory.Descent.UniversallyInjective.CharacterModule

/-!
# The base change of the equalizer of a descent datum

Let $R \to A$ be a map of commutative rings and $D$ a descent datum of modules. The base change to
$A$ of the inclusion of the invariants of $D$ equalizes the two maps of the descent diagram. If
$R \to A$ is universally injective, then the duals of the maps $P \to A \otimes_R P$ have sections
natural in $P$.

## Main definitions

* `ModuleCat.baseChangeSection`: the natural sections.
* `ModuleCat.tensorPushforwardComparison`: the base change of the inclusion of the invariants.

## Main results

* `ModuleCat.tensorPushforwardComparison_condition`: it equalizes the two maps.
* `ModuleCat.dual_unitBaseChangeMap_comp_baseChangeSection` and
  `ModuleCat.baseChangeSection_comp_dual`: the sections are sections, and they are natural.

## References

* [Stacks Project, Tag 08WV](https://stacks.math.columbia.edu/tag/08WV)
* [Stacks Project, Tag 08X7](https://stacks.math.columbia.edu/tag/08X7)
-/

@[expose] public section

universe u v w

noncomputable section

namespace ModuleCat

open CategoryTheory TensorProduct
open scoped ModuleCat.Algebra

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

/-- The map `p ↦ 1 ⊗ p` from a module to its base change along `R → A`. -/
noncomputable def unitBaseChangeMap
    (P : Type w) [AddCommGroup P] [Module R P] : P →ₗ[R] A ⊗[R] P :=
  TensorProduct.mk R A P (1 : A)

/-- For a universally injective algebra map `R → A`, the dual `A^∨ → R^∨` has an `R`-linear
section. See also [Stacks, Tag 08WV]. -/
theorem exists_characterModule_section
    (h : DCAG.UniversalInjectivity.LocalizationCriteria.UniversallyInjective.{u}
      (Algebra.linearMap R A)) :
    ∃ s : CharacterModule R →ₗ[R] CharacterModule A,
      CharacterModule.dual (Algebra.linearMap R A) ∘ₗ s = LinearMap.id := by
  obtain ⟨χ, hχ⟩ := CharacterModule.dual_surjective_of_injective _
    ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).mpr (h (CharacterModule R)))
    (CharacterModule.homEquiv LinearMap.id)
  exact ⟨CharacterModule.homEquiv.symm χ, LinearMap.ext fun c ↦ CharacterModule.ext _ fun r ↦
    DFunLike.congr_fun hχ (c ⊗ₜ[R] r)⟩

variable {R A}

/-- The map `P^∨ → (A ⊗[R] P)^∨` that a linear map `s : R^∨ → A^∨` induces: it sends `χ` to the
character `a ⊗ p ↦ s (r ↦ χ (r • p)) a`. -/
def baseChangeSection (s : CharacterModule R →ₗ[R] CharacterModule A) (P : Type*)
    [AddCommGroup P] [Module R P] : CharacterModule P →ₗ[R] CharacterModule (A ⊗[R] P) :=
  CharacterModule.dual (TensorProduct.comm R A P).toLinearMap ∘ₗ
    _root_.functorialCharacterModuleSection s P ∘ₗ
      CharacterModule.dual (TensorProduct.rid R P).toLinearMap

/-- The values of `baseChangeSection` on pure tensors. -/
theorem baseChangeSection_apply_tmul (s : CharacterModule R →ₗ[R] CharacterModule A)
    {P : Type*} [AddCommGroup P] [Module R P] (χ : CharacterModule P) (a : A) (p : P) :
    baseChangeSection s P χ (a ⊗ₜ[R] p) =
      s (CharacterModule.dual (LinearMap.toSpanSingleton R P p) χ) a :=
  congrArg (fun c ↦ s c a) (CharacterModule.ext _ fun r ↦ congrArg χ (TensorProduct.rid_tmul p r))

/-- If `s` is a section of the dual of `R → A`, then `baseChangeSection s P` is one of the dual of
`P → A ⊗[R] P`. -/
theorem dual_unitBaseChangeMap_comp_baseChangeSection
    {s : CharacterModule R →ₗ[R] CharacterModule A}
    (hs : CharacterModule.dual (Algebra.linearMap R A) ∘ₗ s = LinearMap.id)
    (P : Type*) [AddCommGroup P] [Module R P] :
    CharacterModule.dual (unitBaseChangeMap R A P) ∘ₗ baseChangeSection s P = LinearMap.id := by
  refine LinearMap.ext fun χ ↦ CharacterModule.ext _ fun p ↦ ?_
  refine (baseChangeSection_apply_tmul s χ 1 p).trans ?_
  let ψ := CharacterModule.dual (LinearMap.toSpanSingleton R P p) χ
  exact (congrArg (s ψ) (map_one (algebraMap R A)).symm).trans
    ((DFunLike.congr_fun (LinearMap.congr_fun hs ψ) 1).trans (congrArg χ (one_smul R p)))

/-- The maps `baseChangeSection s P` are natural in `P`. -/
theorem baseChangeSection_comp_dual (s : CharacterModule R →ₗ[R] CharacterModule A)
    {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] (k : P →ₗ[R] Q) :
    baseChangeSection s P ∘ₗ CharacterModule.dual k =
      CharacterModule.dual (k.lTensor A) ∘ₗ baseChangeSection s Q := by
  refine LinearMap.ext fun χ ↦ CharacterModule.ext _ fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans
      (map_add ((CharacterModule.dual (k.lTensor A) ∘ₗ baseChangeSection s Q) χ) x y).symm)
  | tmul a p =>
    refine (baseChangeSection_apply_tmul s (CharacterModule.dual k χ) a p).trans
      (Eq.trans ?_ (baseChangeSection_apply_tmul s χ a (k p)).symm)
    exact congrArg (fun c ↦ s c a) (CharacterModule.ext _ fun r ↦ congrArg χ (map_smul k r p))

variable (R A)

/-- The base change to `A` of the inclusion of the invariants of a descent datum. -/
def tensorPushforwardComparison
    (D : DescentData.{u, v, w} R A) :
    (A ⊗[R] invariantSubmodule R A D) →ₗ[A]
      (A ⊗[R] restrictModule R A D.module) where
  toFun := (invariantSubmodule R A D).subtype.lTensor A
  map_add' := (invariantSubmodule R A D).subtype.lTensor A |>.map_add
  map_smul' a x := (LinearMap.smul_lTensor
    ((invariantSubmodule R A D).subtype) a x).symm

/-- The map `tensorPushforwardComparison` sends `a ⊗ m` to the image of `(a • m) ⊗ 1` under the
transition isomorphism. -/
@[stacks 08X7 "comparison formula"]
theorem tensorPushforwardComparison_tmul
    (D : DescentData.{u, v, w} R A)
    (a : A) (m : invariantSubmodule R A D) :
    tensorPushforwardComparison R A D (a ⊗ₜ[R] m) =
      D.transitionRestrictScalars R A
        ((a • (m.1 : restrictModule R A D.module)) ⊗ₜ[R] (1 : A)) := by
  change a ⊗ₜ[R] m.1 = D.transition ((a • m.1) ⊗ₜ[R] (1 : A))
  have hinv : D.transition (m.1 ⊗ₜ[R] (1 : A)) = (1 : A) ⊗ₜ[R] m.1 := m.2
  have h := D.transition.map_smul (a ⊗ₜ[R] (1 : A)) (m.1 ⊗ₜ[R] (1 : A))
  rw [sourceTensor_smul_tmul, hinv, targetTensor_smul_tmul] at h
  have hscalar : restrictedScalarAction R A D.module a m.1 =
      a • (m.1 : restrictModule R A D.module) :=
    restrictedScalarAction_apply R A D.module a m.1
  rw [hscalar] at h
  simpa only [one_mul, mul_one, map_one, Module.End.one_apply] using h.symm

/-- The map `tensorPushforwardComparison` equalizes the two maps of the descent diagram. -/
@[stacks 08X7 "fork condition"]
theorem tensorPushforwardComparison_condition
    (D : DescentData.{u, v, w} R A) :
    ModuleCat.ofHom (tensorPushforwardComparison R A D) ≫
        ModuleCat.ofHom (DescentData.transition12AfterUnitHom R A D) =
      ModuleCat.ofHom (tensorPushforwardComparison R A D) ≫
        ModuleCat.ofHom (DescentData.rightUnitBaseChangeHom R A D) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  change DescentData.transition12AfterUnitHom R A D (tensorPushforwardComparison R A D x) =
    DescentData.rightUnitBaseChangeHom R A D (tensorPushforwardComparison R A D x)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m =>
    have h : DescentData.transition12AfterUnit R A D (a ⊗ₜ[R] m.1) =
        DescentData.rightUnitBaseChange R A D (a ⊗ₜ[R] m.1) := by
      simp only [DescentData.transition12AfterUnit, transition12, LinearMap.coe_comp,
        LinearEquiv.coe_coe, Function.comp_apply, LinearMap.flip_apply, mk_apply, assoc_tmul,
        LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars, DescentData.rightUnitBaseChange,
        map_tmul, LinearMap.id_coe, id_eq]
      rw [← DescentData.transitionRestrictScalars_apply R A D, m.2]
      simp
    exact h

end ModuleCat
