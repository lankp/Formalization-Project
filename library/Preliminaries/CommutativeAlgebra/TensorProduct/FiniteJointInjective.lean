/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/TensorProduct/FiniteJointInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Basic

/-!
# Tensor products of jointly injective families

A family of linear maps on `M` is jointly injective if only `0` is mapped to `0` by all of them.

## Main results

* `TensorProduct.eq_zero_of_map_eq_zero_of_jointly_injective`: let `f i : M → M' i` and
  `g j : N → N' j` be finite jointly injective families. If `N` and `∏ M' i` are flat, then the
  family `f i ⊗ g j` is jointly injective.
* `TensorProduct.eq_zero_of_lTensor_proj`, `TensorProduct.eq_zero_of_rTensor_proj`,
  `TensorProduct.eq_zero_of_map_proj`: the projections of finite products.
-/

@[expose] public section

open scoped TensorProduct

namespace TensorProduct

universe u v w

variable {R : Type u} [CommRing R]

/-! ### The components of the comparison with a product -/

section Components

variable {M : Type v} [AddCommGroup M] [Module R M]
  {J : Type w} {N : J → Type*} [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]

/-- The `j`-th component of `TensorProduct.piRightHom` is
`LinearMap.lTensor _ (LinearMap.proj j)`. -/
theorem piRightHom_apply_eq_lTensor_proj (w : M ⊗[R] (∀ j, N j)) (j : J) :
    piRightHom R R M N w j = LinearMap.lTensor M (LinearMap.proj j) w := by
  induction w using TensorProduct.inductionOn with
  | tmul x f => simp
  | add w w' hw hw' => simp [hw, hw']

end Components

section BothComponents

variable {I J : Type*}
  {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  {N : J → Type*} [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]

/-- Projecting the two factors one at a time is projecting them together. -/
theorem lTensor_rTensor_proj_apply (i : I) (j : J) (w : (∀ i, M i) ⊗[R] (∀ j, N j)) :
    LinearMap.lTensor (M i) (LinearMap.proj j)
        (LinearMap.rTensor (∀ j, N j) (LinearMap.proj i) w)
      = TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) w := by
  induction w using TensorProduct.inductionOn with
  | tmul x y => simp
  | add w w' hw hw' => simp [hw, hw']

end BothComponents

/-! ### Detection by the projections -/

section Right

variable {M : Type v} [AddCommGroup M] [Module R M]
  {J : Type w} [Finite J] {N : J → Type*} [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]

/-- An element of `M ⊗ ∏ⱼ N j` killed by every projection is zero, for a finite index type. -/
theorem eq_zero_of_lTensor_proj (w : M ⊗[R] (∀ j, N j))
    (h : ∀ j, LinearMap.lTensor M (LinearMap.proj j) w = 0) : w = 0 := by
  classical
  let _ := Fintype.ofFinite J
  refine (piRight R R M N).injective ?_
  rw [map_zero]
  funext j
  rw [piRight_apply, piRightHom_apply_eq_lTensor_proj]
  exact h j

end Right

section Left

variable {N : Type v} [AddCommGroup N] [Module R N]
  {I : Type w} [Finite I] {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- An element of `(∏ᵢ M i) ⊗ N` killed by every projection is zero, for a finite index type. -/
theorem eq_zero_of_rTensor_proj (w : (∀ i, M i) ⊗[R] N)
    (h : ∀ i, LinearMap.rTensor N (LinearMap.proj i) w = 0) : w = 0 := by
  refine (TensorProduct.comm R (∀ i, M i) N).injective ?_
  rw [map_zero]
  refine eq_zero_of_lTensor_proj _ fun i ↦ ?_
  rw [LinearMap.lTensor_comm, h i, map_zero]

end Left

section Both

variable {I J : Type*} [Finite I] [Finite J]
  {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  {N : J → Type*} [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]

/-- An element of `(∏ᵢ M i) ⊗ (∏ⱼ N j)` killed by every `proj i ⊗ proj j` is zero, for finite index
types. -/
theorem eq_zero_of_map_proj (w : (∀ i, M i) ⊗[R] (∀ j, N j))
    (h : ∀ i j, TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) w = 0) : w = 0 := by
  refine eq_zero_of_rTensor_proj _ fun i ↦ eq_zero_of_lTensor_proj _ fun j ↦ ?_
  rw [lTensor_rTensor_proj_apply]
  exact h i j

end Both

/-! ### The conclusion -/

section Conclusion

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {I J : Type*}
  {M' : I → Type*} [∀ i, AddCommGroup (M' i)] [∀ i, Module R (M' i)]
  {N' : J → Type*} [∀ j, AddCommGroup (N' j)] [∀ j, Module R (N' j)]

/-- Projecting a tensor product of two `LinearMap.pi`s is the tensor product of the two
components. -/
theorem map_proj_map_pi_apply (f : ∀ i, M →ₗ[R] M' i) (g : ∀ j, N →ₗ[R] N' j) (i : I) (j : J)
    (z : M ⊗[R] N) :
    TensorProduct.map (LinearMap.proj i) (LinearMap.proj j)
        (TensorProduct.map (LinearMap.pi f) (LinearMap.pi g) z)
      = TensorProduct.map (f i) (g j) z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add z z' hz hz' => simp [hz, hz']

/-- A family of maps of which only `0` is killed by every member has injective `LinearMap.pi`. -/
private theorem injective_pi_of_forall_eq_zero {A : Type*} [AddCommGroup A] [Module R A]
    {K : Type*} {B : K → Type*} [∀ k, AddCommGroup (B k)] [∀ k, Module R (B k)]
    (f : ∀ k, A →ₗ[R] B k) (hf : ∀ x : A, (∀ k, f k x = 0) → x = 0) :
    Function.Injective (LinearMap.pi f) :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ hf x fun k ↦ congrFun hx k

/-- If only `0 : M` is killed by every `f i` and only `0 : N` by every `g j`, then only
`0 : M ⊗_R N` is killed by every `f i ⊗ g j`, for finite index types. -/
theorem eq_zero_of_map_eq_zero_of_jointly_injective [Finite I] [Finite J]
    [Module.Flat R (∀ i, M' i)] [Module.Flat R N]
    (f : ∀ i, M →ₗ[R] M' i) (g : ∀ j, N →ₗ[R] N' j)
    (hf : ∀ x : M, (∀ i, f i x = 0) → x = 0) (hg : ∀ y : N, (∀ j, g j y = 0) → y = 0)
    (z : M ⊗[R] N) (h : ∀ i j, TensorProduct.map (f i) (g j) z = 0) : z = 0 := by
  refine (TensorProduct.map_injective_of_flat_flat (LinearMap.pi f) (LinearMap.pi g)
    (injective_pi_of_forall_eq_zero f hf) (injective_pi_of_forall_eq_zero g hg)) ?_
  rw [map_zero]
  refine eq_zero_of_map_proj _ fun i j ↦ ?_
  rw [map_proj_map_pi_apply]
  exact h i j

end Conclusion

end TensorProduct
