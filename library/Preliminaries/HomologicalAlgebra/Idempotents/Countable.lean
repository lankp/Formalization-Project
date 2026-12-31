/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Idempotents/Countable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Idempotent completeness from countable products

## Main definitions

* `CategoryTheory.Idempotents.idempotentTelescope`: the endomorphism
  `(aₙ)ₙ ↦ (p aₙ + (1 - p) aₙ₊₁)ₙ` of `∏ₙ Z` given by an idempotent `p` of `Z`.

## Main results

* `isIdempotentComplete_of_hasCountableProducts`,
  `isIdempotentComplete_of_hasCountableCoproducts`: a preadditive category with countable powers
  and kernels of split epimorphisms, or dually, is idempotent complete.

## References

* [Stacks Project, Tag 05QV](https://stacks.math.columbia.edu/tag/05QV)
-/

@[expose] public section

open CategoryTheory Limits Preadditive Idempotents

variable {C : Type*} [Category* C] [Preadditive C]

namespace CategoryTheory.Idempotents

variable {Z : C} (p : Z ⟶ Z) [HasProduct fun _ : ℕ ↦ Z]

/-- The endomorphism `(aₙ)ₙ ↦ (p aₙ + (1 - p) aₙ₊₁)ₙ` of `∏ₙ Z` given by an endomorphism `p` of
`Z`. -/
noncomputable def idempotentTelescope : (∏ᶜ fun _ : ℕ ↦ Z) ⟶ ∏ᶜ fun _ : ℕ ↦ Z :=
  Pi.lift fun n ↦ Pi.π _ n ≫ p + Pi.π _ (n + 1) ≫ (𝟙 Z - p)

/-- The `n`-th component of the telescope of `p` is `πₙ ≫ p + πₙ₊₁ ≫ (1 - p)`. -/
@[reassoc (attr := simp)]
lemma idempotentTelescope_π (n : ℕ) :
    idempotentTelescope p ≫ Pi.π _ n = Pi.π _ n ≫ p + Pi.π _ (n + 1) ≫ (𝟙 Z - p) :=
  Pi.lift_comp_π _ n

/-- The `n`-th component of the composition of `g` with the telescope of `p`. -/
private lemma comp_idempotentTelescope_π {A : C} (g : A ⟶ ∏ᶜ fun _ : ℕ ↦ Z) (n : ℕ) :
    (g ≫ idempotentTelescope p) ≫ Pi.π _ n
      = (g ≫ Pi.π _ n) ≫ p + (g ≫ Pi.π _ (n + 1)) ≫ (𝟙 Z - p) := by
  rw [Category.assoc, idempotentTelescope_π, Preadditive.comp_add, Category.assoc, Category.assoc]

/-- The telescope of an idempotent is a split epimorphism. -/
lemma isSplitEpi_idempotentTelescope (hp : p ≫ p = p) : IsSplitEpi (idempotentTelescope p) := by
  obtain ⟨σ, hσ0, hσs⟩ : ∃ σ : (∏ᶜ fun _ : ℕ ↦ Z) ⟶ ∏ᶜ fun _ : ℕ ↦ Z,
      σ ≫ Pi.π _ 0 = Pi.π _ 0 ∧
      ∀ m, σ ≫ Pi.π _ (m + 1) = Pi.π _ m ≫ (𝟙 Z - p) + Pi.π _ (m + 1) ≫ p :=
    ⟨Pi.lift fun n ↦ n.casesOn (Pi.π _ 0) fun m ↦ Pi.π _ m ≫ (𝟙 Z - p) + Pi.π _ (m + 1) ≫ p,
      Pi.lift_comp_π _ 0, fun m ↦ Pi.lift_comp_π _ (m + 1)⟩
  refine .mk' ⟨σ, Pi.hom_ext _ _ fun n ↦ ?_⟩
  rw [comp_idempotentTelescope_π, Category.id_comp]
  cases n with
  | zero => simp [hσ0, hσs, hp]
  | succ m => simp [hσs, hp]

section Kernel

variable [HasKernel (idempotentTelescope p)]

/-- The components `κₙ` of the kernel of the telescope of `p` satisfy
`κₙ ≫ p + κₙ₊₁ ≫ (1 - p) = 0`. -/
lemma kernelι_idempotentTelescope_condition (n : ℕ) :
    (kernel.ι (idempotentTelescope p) ≫ Pi.π _ n) ≫ p
      + (kernel.ι (idempotentTelescope p) ≫ Pi.π _ (n + 1)) ≫ (𝟙 Z - p) = 0 := by
  rw [← comp_idempotentTelescope_π, kernel.condition, zero_comp]

/-- The components `κₙ` of the kernel of the telescope of an idempotent `p` satisfy `κₙ ≫ p = 0`. -/
lemma kernelι_idempotentTelescope_π_comp (hp : p ≫ p = p) (n : ℕ) :
    (kernel.ι (idempotentTelescope p) ≫ Pi.π _ n) ≫ p = 0 := by
  simpa [hp] using congr((· ≫ p) $(kernelι_idempotentTelescope_condition p n))

/-- The components `κₙ` with `n > 0` of the kernel of the telescope of an idempotent are zero. -/
lemma kernelι_idempotentTelescope_π_succ (hp : p ≫ p = p) (m : ℕ) :
    kernel.ι (idempotentTelescope p) ≫ Pi.π _ (m + 1) = 0 := by
  rw [← Category.comp_id (kernel.ι (idempotentTelescope p) ≫ Pi.π _ (m + 1)),
    ← add_sub_cancel p (𝟙 Z), Preadditive.comp_add, kernelι_idempotentTelescope_π_comp p hp]
  nth_rw 1 [← kernelι_idempotentTelescope_π_comp p hp m, kernelι_idempotentTelescope_condition]

/-- The component `κ₀` of the kernel of the telescope of an idempotent is a monomorphism. -/
lemma mono_kernelι_idempotentTelescope_π_zero (hp : p ≫ p = p) :
    Mono (kernel.ι (idempotentTelescope p) ≫ Pi.π _ 0) := ⟨fun {A} a b hab ↦ by
  rw [← cancel_mono (kernel.ι (idempotentTelescope p))]
  refine Pi.hom_ext _ _ fun n ↦ ?_
  cases n with
  | zero => simpa
  | succ m => simp [kernelι_idempotentTelescope_π_succ p hp]⟩

end Kernel

/-- An idempotent has a kernel if its telescope has one. -/
lemma hasKernel_of_hasKernel_idempotentTelescope (hp : p ≫ p = p)
    [HasKernel (idempotentTelescope p)] : HasKernel p := by
  have := mono_kernelι_idempotentTelescope_π_zero p hp
  refine HasLimit.mk ⟨KernelFork.ofι _ (kernelι_idempotentTelescope_π_comp p hp 0),
    KernelFork.IsLimit.ofι' _ (kernelι_idempotentTelescope_π_comp p hp 0) fun {A} k hk ↦ ?_⟩
  -- The map with `k` in component `0` and `0` elsewhere factors through `kernel Φ`.
  set ψ : A ⟶ ∏ᶜ (fun _ : ℕ ↦ Z) := Pi.lift fun n ↦ n.casesOn k fun _ ↦ 0
  refine ⟨kernel.lift _ ψ (Pi.hom_ext _ _ fun n ↦ ?_), by simp [ψ]⟩
  rw [comp_idempotentTelescope_π, zero_comp]
  cases n with
  | zero => simpa [ψ, Pi.lift_comp_π]
  | succ m => simp +zetaDelta

end CategoryTheory.Idempotents

/-- A preadditive category in which every object has a countable power and every split epimorphism
has a kernel is idempotent complete. -/
@[stacks 05QV "(1)"]
lemma isIdempotentComplete_of_hasCountableProducts [∀ Z : C, HasProduct fun _ : ℕ ↦ Z]
    (h : ∀ {X Y : C} (f : X ⟶ Y) [IsSplitEpi f], HasKernel f) : IsIdempotentComplete C :=
  Idempotents.isIdempotentComplete_iff_idempotents_have_kernels C |>.2 fun _ p hp ↦
    have : HasKernel (idempotentTelescope p) := @h _ _ _ (isSplitEpi_idempotentTelescope p hp)
    hasKernel_of_hasKernel_idempotentTelescope p hp

/-- A preadditive category in which every object has a countable copower and every split
monomorphism has a cokernel is idempotent complete. -/
@[stacks 05QV "(2)"]
lemma isIdempotentComplete_of_hasCountableCoproducts [∀ Z : C, HasCoproduct fun _ : ℕ ↦ Z]
    (h : ∀ {X Y : C} (f : X ⟶ Y) [IsSplitMono f], HasCokernel f) : IsIdempotentComplete C := by
  rw [← Idempotents.isIdempotentComplete_iff_opposite]
  apply isIdempotentComplete_of_hasCountableProducts
  intro _ _ g _
  have : IsSplitMono g.unop := ⟨⟨⟨(section_ g).unop, by rw [← unop_comp, IsSplitEpi.id, unop_id]⟩⟩⟩
  exact HasLimit.mk ⟨_, CokernelCofork.IsColimit.ofπOp (cokernel.π g.unop)
    (cokernel.condition g.unop) (cokernelIsCokernel g.unop)⟩
