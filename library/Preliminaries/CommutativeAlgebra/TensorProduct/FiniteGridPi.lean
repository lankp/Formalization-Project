/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/TensorProduct/FiniteGridPi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Tensor products of two finite products

## Main results

* `TensorProduct.exists_map_proj_eq`: for finite families of modules, every family of elements of
  the `A i ⊗ B j` comes from an element of `(∏ᵢ A i) ⊗ (∏ⱼ B j)`.
* `TensorProduct.map_sub_left`, `TensorProduct.map_sub_right`: `TensorProduct.map` of
  differences.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace TensorProduct

variable {R : Type*} [CommRing R]

section Components

variable {A A' A'' B B' B'' : Type*} [AddCommGroup A] [Module R A] [AddCommGroup A']
  [Module R A'] [AddCommGroup A''] [Module R A''] [AddCommGroup B] [Module R B]
  [AddCommGroup B'] [Module R B'] [AddCommGroup B''] [Module R B'']

/-- `(f - f') ⊗ g = f ⊗ g - f' ⊗ g`. -/
theorem map_sub_left (u u' : A →ₗ[R] A') (q : B →ₗ[R] B') (w : A ⊗[R] B) :
    map (u - u') q w = map u q w - map u' q w := by
  induction w using TensorProduct.inductionOn with
  | tmul x y => simp [TensorProduct.sub_tmul]
  | add w w' hw hw' =>
    rw [map_add, map_add, map_add, hw, hw']
    abel

/-- `f ⊗ (g - g') = f ⊗ g - f ⊗ g'`. -/
theorem map_sub_right (u : A →ₗ[R] A') (q q' : B →ₗ[R] B') (w : A ⊗[R] B) :
    map u (q - q') w = map u q w - map u q' w := by
  induction w using TensorProduct.inductionOn with
  | tmul x y => simp [TensorProduct.tmul_sub]
  | add w w' hw hw' =>
    rw [map_add, map_add, map_add, hw, hw']
    abel

end Components

section Grid

variable {I J : Type*} {A : I → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
  {B : J → Type*} [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]

/-- Every family of elements of the `A i ⊗ B j` comes from one element of `(∏ᵢ A i) ⊗ (∏ⱼ B j)`, for
finite index types. -/
theorem exists_map_proj_eq [Finite I] [Finite J] (z : ∀ i, ∀ j, A i ⊗[R] B j) :
    ∃ w : (∀ i, A i) ⊗[R] (∀ j, B j),
      ∀ i j, TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) w = z i j := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let e : ((∀ i, A i) ⊗[R] (∀ j, B j)) ≃ₗ[R] ∀ i, ∀ j, (A i ⊗[R] B j) :=
    (TensorProduct.comm R _ _).trans
      ((TensorProduct.piRight R R (∀ j, B j) A).trans
        (LinearEquiv.piCongrRight fun i ↦
          (TensorProduct.comm R (∀ j, B j) (A i)).trans (TensorProduct.piRight R R (A i) B)))
  obtain ⟨w, rfl⟩ := e.surjective z
  refine ⟨w, fun i j ↦ ?_⟩
  induction w using TensorProduct.inductionOn with
  | tmul x y => simp [e]
  | add w w' hw hw' => simp [hw, hw']

end Grid

end TensorProduct
