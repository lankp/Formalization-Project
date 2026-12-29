/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/MittagLeffler/ShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.MittagLeffler.TensorProductPi

/-!
# Mittag-Leffler modules in a universally exact sequence

## Main results

* `Function.Exact.mittagLeffler_M₁_and_mittagLeffler_M₂_of_forall_rTensor_injective`: let
  `0 → M₁ → M₂ → M₃ → 0` be universally exact. If `M₂` is Mittag-Leffler, so is `M₁`; if `M₁` and
  `M₃` are, so is `M₂`.

## References

* [Stacks Project, Tag 059N](https://stacks.math.columbia.edu/tag/059N)
-/

@[expose] public section

universe u v

@[expose] public section

/-! ### Naturality of the comparison map in its module argument -/

section Naturality

open TensorProduct

variable {R : Type*} [CommSemiring R] {M M' : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] {A : Type*} (Q : A → Type*) [∀ α, AddCommMonoid (Q α)]
  [∀ α, Module R (Q α)]

/-- The comparison map `M ⊗[R] (∀ α, Q α) → ∀ α, M ⊗[R] Q α` is natural in `M`: for `R`-linear
`f : M → M'` the square with vertical maps `TensorProduct.piRightHom` and horizontal maps induced
by `f` commutes. -/
private lemma piRightHom_comp_rTensor (f : M →ₗ[R] M') :
    piRightHom R R M' Q ∘ₗ LinearMap.rTensor (∀ α, Q α) f =
      (LinearMap.piMap fun α ↦ LinearMap.rTensor (Q α) f) ∘ₗ piRightHom R R M Q := by
  ext x q
  simp

/-- Naturality of `TensorProduct.piRightHom` in its module argument, componentwise. -/
private lemma piRightHom_rTensor_apply (f : M →ₗ[R] M') (x : M ⊗[R] (∀ α, Q α)) (α : A) :
    piRightHom R R M' Q (LinearMap.rTensor (∀ α, Q α) f x) α
      = LinearMap.rTensor (Q α) f (piRightHom R R M Q x α) :=
  congr_fun (LinearMap.congr_fun (piRightHom_comp_rTensor Q f) x) α

end Naturality

namespace DCAG.MittagLeffler.UniversallyExact

open TensorProduct

/-! ### Injectivity of the comparison map along a universally injective map -/

section Injectivity

variable {R : Type*} [CommSemiring R] {M M' : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] {A : Type*} (Q : A → Type*) [∀ α, AddCommMonoid (Q α)]
  [∀ α, Module R (Q α)]

/-- If `f : M → M'` stays injective after tensoring with `∀ α, Q α` and the comparison map of `M'`
for the family `Q` is injective, then so is the comparison map of `M`: the composite along the top
and right of the naturality square is injective, hence so is the composite along its left and
bottom, hence so is the left factor of that composite. -/
private lemma piRightHom_injective_of_rTensor_injective (f : M →ₗ[R] M')
    (hf : Function.Injective (LinearMap.rTensor (∀ α, Q α) f))
    (h : Function.Injective (piRightHom R R M' Q)) :
    Function.Injective (piRightHom R R M Q) := by
  have hcomp := h.comp hf
  rw [← LinearMap.coe_comp, piRightHom_comp_rTensor, LinearMap.coe_comp] at hcomp
  exact hcomp.of_comp

end Injectivity

/-! ### The chase in the two rows -/

section Exact

variable {R : Type*} [CommRing R] {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] {A : Type*} (Q : A → Type*)
  [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)]

/-- Let `0 → M₁ →[f₁] M₂ →[f₂] M₃ → 0` be exact with `f₁ ⊗ id_{Q α}` injective for every `α`, and
let the comparison maps of `M₁` and of `M₃` for the family `Q` be injective. Then so is that of
`M₂`: an element `x` of its kernel dies in every `M₃ ⊗[R] Q α`, hence in `M₃ ⊗[R] (∀ α, Q α)` by
injectivity for `M₃`, hence is `(f₁ ⊗ id) y` by right exactness of `· ⊗ (∀ α, Q α)`; the image of
`y` under the comparison map of `M₁` then dies componentwise in `M₂ ⊗[R] Q α`, so `y = 0`. -/
private lemma piRightHom_injective_of_exact {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃}
    (h : Function.Exact f₁ f₂) (h₂ : Function.Surjective f₂)
    (hf₁ : ∀ α, Function.Injective (LinearMap.rTensor (Q α) f₁))
    (h₁ : Function.Injective (piRightHom R R M₁ Q))
    (h₃ : Function.Injective (piRightHom R R M₃ Q)) :
    Function.Injective (piRightHom R R M₂ Q) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx₃ : LinearMap.rTensor (∀ α, Q α) f₂ x = 0 :=
    (map_eq_zero_iff _ h₃).mp <| funext fun α => by
      rw [piRightHom_rTensor_apply, hx]; simp
  obtain ⟨y, hy⟩ := (rTensor_exact (∀ α, Q α) h h₂ x).mp hx₃
  have hy₀ : y = 0 := (map_eq_zero_iff _ h₁).mp <| funext fun α =>
    (map_eq_zero_iff _ (hf₁ α)).mp <| by
      rw [← piRightHom_rTensor_apply, hy]; exact congr_fun hx α
  rw [← hy, hy₀, map_zero]

end Exact

/-! ### The main result -/

/-- Let `0 → M₁ →[f₁] M₂ →[f₂] M₃ → 0` be a universally exact sequence of `R`-modules, that is, a
short exact sequence for which `f₁ ⊗ id_T : M₁ ⊗ T → M₂ ⊗ T` is injective for every `R`-module `T`.
Then (1) if `M₂` is Mittag-Leffler, so is `M₁`, and (2) if `M₁` and `M₃` are Mittag-Leffler, so is
`M₂`. Being Mittag-Leffler is spelled out in the intrinsic form 059E (1): every map `f : P → M`
from a finitely presented module dominates and is dominated by a map `g : P → Q` into a finitely
presented module, domination meaning `Ker(f ⊗ id_N) = Ker(g ⊗ id_N)` for every `R`-module `N`. -/
@[stacks 059N "Mittag-Leffler is spelled out inline as condition (1) of 059E, as in 059M and
05CQ; universal exactness is `h`, `h₂` and injectivity of `f₁ ⊗ id_T` for every `T`, as in
058K (1). The two items are the two conjuncts."]
public theorem
    _root_.Function.Exact.mittagLeffler_M₁_and_mittagLeffler_M₂_of_forall_rTensor_injective
    {R : Type u} [CommRing R] [Small.{v} R] {M₁ M₂ M₃ : Type v} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] {f₁ : M₁ →ₗ[R] M₂}
    {f₂ : M₂ →ₗ[R] M₃} (h : Function.Exact f₁ f₂) (h₂ : Function.Surjective f₂)
    (hf₁ : ∀ (T : Type v) [AddCommGroup T] [Module R T], Function.Injective (f₁.rTensor T)) :
    ((∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
          (f : P →ₗ[R] M₂), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
            (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N]
              [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N)) →
        ∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
          (f : P →ₗ[R] M₁), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
            (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N]
              [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N)) ∧
      ((∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
            (f : P →ₗ[R] M₁), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
              (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N]
                [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N)) →
        (∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
            (f : P →ₗ[R] M₃), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
              (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N]
                [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N)) →
        ∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
          (f : P →ₗ[R] M₂), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
            (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N]
              [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N)) := by
  refine ⟨fun hM₂ => ?_, fun hM₁ hM₃ => ?_⟩
  · -- (1) `M₂` Mittag-Leffler implies `M₁` Mittag-Leffler.
    rw [Module.mittagLeffler_iff_piRightHom_injective R M₁]
    intro A Q _ _
    exact piRightHom_injective_of_rTensor_injective Q f₁ (hf₁ _)
      ((Module.mittagLeffler_iff_piRightHom_injective R M₂).mp hM₂ A Q)
  · -- (2) `M₁` and `M₃` Mittag-Leffler implies `M₂` Mittag-Leffler.
    rw [Module.mittagLeffler_iff_piRightHom_injective R M₂]
    intro A Q _ _
    exact piRightHom_injective_of_exact Q h h₂ (fun α => hf₁ (Q α))
      ((Module.mittagLeffler_iff_piRightHom_injective R M₁).mp hM₁ A Q)
      ((Module.mittagLeffler_iff_piRightHom_injective R M₃).mp hM₃ A Q)

end DCAG.MittagLeffler.UniversallyExact

end

@[expose] public section

end

@[expose] public section

end

@[expose] public section

end
