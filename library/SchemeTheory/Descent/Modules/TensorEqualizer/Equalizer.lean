/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Modules/TensorEqualizer/Equalizer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.Modules.TensorEqualizer.CharacterDuality
public import SchemeTheory.Descent.Modules.TensorEqualizer.Comparison

/-!
# The base change of the equalizer of a descent datum is an equalizer

## Main definitions

* `ModuleCat.isLimitTensorPushforward`: for a universally injective map `R → A` of commutative
  rings, the base change to `A` of the equalizer that defines the invariants of a descent datum is
  an equalizer.

## References

* [Stacks Project, Tag 08X7](https://stacks.math.columbia.edu/tag/08X7)
-/

@[expose] public section

universe u v w

noncomputable section

namespace ModuleCat

open CategoryTheory TensorProduct
open scoped ModuleCat.Algebra

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

variable {R A} in
/-- Let `k : N → A ⊗[R] N` be linear, `u : N → A ⊗[R] N` the map `n ↦ 1 ⊗ n` and `i : I → N` the
equalizer of `k` and `u`. If the dual of `R → A` has a section and the duals of `A ⊗ k`, `A ⊗ u` and
`k` form a split coequalizer, then so do those of `k`, `u` and `i`. -/
private theorem isSplitCoequalizer_dual_of_exact
    {s : CharacterModule R →ₗ[R] CharacterModule A}
    (hs : CharacterModule.dual (Algebra.linearMap R A) ∘ₗ s = LinearMap.id)
    {N I : Type*} [AddCommGroup N] [Module R N] [AddCommGroup I] [Module R I]
    (k : N →ₗ[R] A ⊗[R] N) (i : I →ₗ[R] N) (hi : Function.Injective i)
    (hexact : Function.Exact i (unitBaseChangeMap R A N - k))
    (hk : LinearMap.IsSplitCoequalizer (CharacterModule.dual (k.lTensor A))
      (CharacterModule.dual ((unitBaseChangeMap R A N).lTensor A)) (CharacterModule.dual k)) :
    LinearMap.IsSplitCoequalizer (CharacterModule.dual k)
      (CharacterModule.dual (unitBaseChangeMap R A N)) (CharacterModule.dual i) := by
  obtain ⟨r₁, t₁, hc, hr, hg, hf⟩ := hk
  let l := unitBaseChangeMap R A N
  let π := CharacterModule.dual i
  have hki : k ∘ₗ i = l ∘ₗ i := LinearMap.ext fun x ↦
    (sub_eq_zero.mp (hexact.apply_apply_eq_zero x)).symm
  have hπ₁ : π ∘ₗ CharacterModule.dual k = π ∘ₗ CharacterModule.dual l := by
    rw [← CharacterModule.dual_comp, ← CharacterModule.dual_comp, hki]
  let γ := CharacterModule.dual l ∘ₗ r₁ ∘ₗ CharacterModule.dual k ∘ₗ baseChangeSection s N
  have hγ : γ ∘ₗ CharacterModule.dual k = γ ∘ₗ CharacterModule.dual l := by
    simp only [γ, l, LinearMap.comp_assoc, baseChangeSection_comp_dual]
    rw [← LinearMap.comp_assoc _ _ (CharacterModule.dual k), hc, LinearMap.comp_assoc]
  have hker : LinearMap.ker π ≤ LinearMap.ker γ := fun x hx ↦ by
    obtain ⟨z, rfl⟩ := (characterModule_dual_exact i (l - k) hexact x).mp hx
    rw [LinearMap.mem_ker, characterModule_dual_sub, LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact (LinearMap.congr_fun hγ z).symm
  have hπ : Function.Surjective π := CharacterModule.dual_surjective_of_injective i hi
  let r := (LinearMap.ker π).liftQ γ hker ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  have hrπ : r ∘ₗ π = γ := LinearMap.ext fun x ↦ by simp [r]
  have hσ (x) : CharacterModule.dual l (baseChangeSection s N x) = x :=
    LinearMap.congr_fun (dual_unitBaseChangeMap_comp_baseChangeSection hs N) x
  have hπγ (x) : π (γ x) = π x := by
    refine (LinearMap.congr_fun hπ₁ _).symm.trans ((congrArg π (LinearMap.congr_fun hr _)).trans ?_)
    exact (LinearMap.congr_fun hπ₁ _).trans (congrArg π (hσ x))
  refine ⟨r, CharacterModule.dual (unitBaseChangeMap R A (A ⊗[R] N)) ∘ₗ t₁ ∘ₗ
    baseChangeSection s N, hπ₁, LinearMap.ext fun z ↦ ?_, LinearMap.ext fun x ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hπ z
    exact (congrArg π (LinearMap.congr_fun hrπ x)).trans (hπγ x)
  · exact (congrArg (CharacterModule.dual l) (LinearMap.congr_fun hg _)).trans (hσ x)
  · rw [hrπ]
    exact LinearMap.ext fun x ↦ congrArg (CharacterModule.dual l) (LinearMap.congr_fun hf _)

/-- The linear map `N → A ⊗[R] N`, `n ↦ φ (n ⊗ 1)`. -/
private def comparison (D : DescentData.{u, v, w} R A) :
    restrictModule R A D.module →ₗ[R] A ⊗[R] restrictModule R A D.module :=
  (D.transitionRestrictScalars R A).toLinearMap ∘ₗ
    (TensorProduct.mk R (restrictModule R A D.module) A).flip 1

/-- The map `x ↦ φ₁₂ (x ⊗ 1)` is `A ⊗ comparison`. -/
private theorem transition12AfterUnit_eq (D : DescentData.{u, v, w} R A) :
    DescentData.transition12AfterUnit R A D =
      (TensorProduct.assoc R A A (restrictModule R A D.module)).symm.toLinearMap ∘ₗ
        (comparison R A D).lTensor A :=
  TensorProduct.ext' fun _ _ ↦ rfl

/-- The map `a ⊗ n ↦ (a ⊗ 1) ⊗ n` is the tensor product of `A` with `n ↦ 1 ⊗ n`. -/
private theorem rightUnitBaseChange_eq (D : DescentData.{u, v, w} R A) :
    DescentData.rightUnitBaseChange R A D =
      (TensorProduct.assoc R A A (restrictModule R A D.module)).symm.toLinearMap ∘ₗ
        (unitBaseChangeMap R A (restrictModule R A D.module)).lTensor A :=
  TensorProduct.ext' fun _ _ ↦ rfl

/-- The duals of `A ⊗ comparison`, of `a ⊗ n ↦ a ⊗ (1 ⊗ n)` and of `comparison` form a split
coequalizer. -/
private theorem isSplitCoequalizer_dual_comparison (D : DescentData.{u, v, w} R A) :
    LinearMap.IsSplitCoequalizer (CharacterModule.dual ((comparison R A D).lTensor A))
      (CharacterModule.dual ((unitBaseChangeMap R A (restrictModule R A D.module)).lTensor A))
      (CharacterModule.dual (comparison R A D)) := by
  obtain ⟨r, t, h, hr, hg, hf⟩ := DescentData.exists_retractions R A D
  rw [transition12AfterUnit_eq] at h hf
  rw [rightUnitBaseChange_eq] at h hg
  let θ := (TensorProduct.assoc R A A (restrictModule R A D.module)).symm
  exact .dual_of_retractions r (t ∘ₗ θ.toLinearMap)
    (LinearMap.ext fun n ↦ θ.injective (h n)) (LinearMap.ext hr) (LinearMap.ext hg)
    (LinearMap.ext hf)

/-- For a universally injective map `R → A`, the base change to `A` of the inclusion of the
invariants is injective, and its image is the equalizer of the two maps of the descent diagram. -/
private theorem injective_and_mem_range
    (h : DCAG.UniversalInjectivity.LocalizationCriteria.UniversallyInjective.{u}
      (Algebra.linearMap R A)) (D : DescentData.{u, v, w} R A) :
    Function.Injective ((invariantSubmodule R A D).subtype.lTensor A) ∧
      ∀ x, DescentData.transition12AfterUnit R A D x = DescentData.rightUnitBaseChange R A D x →
        x ∈ LinearMap.range ((invariantSubmodule R A D).subtype.lTensor A) := by
  obtain ⟨s, hs⟩ := exists_characterModule_section R A h
  have hexact : Function.Exact (invariantSubmodule R A D).subtype
      (unitBaseChangeMap R A (restrictModule R A D.module) - comparison R A D) := fun n ↦ by
    rw [LinearMap.sub_apply, sub_eq_zero, eq_comm, Submodule.coe_subtype, Subtype.range_coe]
    exact Iff.rfl
  have hsplit := (isSplitCoequalizer_dual_of_exact hs _ _ (Submodule.injective_subtype _) hexact
    (isSplitCoequalizer_dual_comparison R A D)).dual_lTensor A
  refine ⟨CharacterModule.dual_surjective_iff_injective.mp ?_, fun x hx ↦ ?_⟩
  · obtain ⟨r, -, -, hr, -⟩ := hsplit
    exact fun χ ↦ ⟨r χ, LinearMap.congr_fun hr χ⟩
  · have hdual := hsplit.exact
    rw [← characterModule_dual_sub] at hdual
    rw [transition12AfterUnit_eq, rightUnitBaseChange_eq] at hx
    exact (exact_of_characterModule_dual_exact _ _ hdual x).mp
      (sub_eq_zero.mpr ((TensorProduct.assoc R A A _).symm.injective hx).symm)

/-- For a universally injective map `R → A`, the base change to `A` of the inclusion of the
invariants of a descent datum is the equalizer of the two maps of the descent diagram. -/
@[stacks 08X7 "equalizer"]
noncomputable def isLimitTensorPushforward
    (h : DCAG.UniversalInjectivity.LocalizationCriteria.UniversallyInjective.{u}
      (Algebra.linearMap R A))
    (D : DescentData.{u, v, w} R A) :
    CategoryTheory.Limits.IsLimit
      (CategoryTheory.Limits.Fork.ofι
        (ModuleCat.ofHom (tensorPushforwardComparison R A D))
        (tensorPushforwardComparison_condition R A D)) :=
  isLimitForkOfInjective _ _ _ _ (by exact (injective_and_mem_range R A h D).1)
    (by exact (injective_and_mem_range R A h D).2)

end ModuleCat
