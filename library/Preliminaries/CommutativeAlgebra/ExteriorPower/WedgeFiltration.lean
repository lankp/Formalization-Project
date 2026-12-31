/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/ExteriorPower/WedgeFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The filtration of an exterior power by the wedges with a submodule

Let `ι : E → H` be a linear map of `B`-modules and `F^k ⋀ⁿ H = ∑_{j ≥ k} (⋀ʲ ι)(⋀ʲ E) ∧ ⋀ⁿ⁻ʲ H`. If
`H ≃ E × G` with `ι` the first inclusion, then `F^k / F^{k+1} ≃ ⋀ᵏ E ⊗ ⋀ⁿ⁻ᵏ G`.

## Main definitions

* `exteriorPower.wedgeLeftMul`: the map `y ↦ (⋀ ι) x ∧ y` for `x ∈ ⋀ʲ E`.
* `exteriorPower.wedgeStep`: the submodule `F^k ⋀ⁿ H`.

## References

* [Stacks Project, Section 0FMK](https://stacks.math.columbia.edu/tag/0FMK)
* [Stacks Project, Tag 0FUM](https://stacks.math.columbia.edu/tag/0FUM)
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace exteriorPower

variable {B : Type*} [CommRing B] {E : Type*} [AddCommGroup E] [Module B E]
  {H : Type*} [AddCommGroup H] [Module B H] {G : Type*} [AddCommGroup G] [Module B G]

/-- The image of `⋀ʲ E` under a linear map lies in `⋀ʲ H`. -/
theorem map_coe_mem (ι : E →ₗ[B] H) {j : ℕ} (x : ⋀[B]^j E) :
    ExteriorAlgebra.map ι (x : ExteriorAlgebra B E) ∈ ⋀[B]^j H := by
  rw [← coe_map]
  exact (map j ι x).2

/-- A wedge of an element of `⋀ʲ` with one of `⋀ᵐ` lies in `⋀ʲ⁺ᵐ`. -/
theorem mul_mem_of_mem {j m n : ℕ} (h : j + m = n) {a b : ExteriorAlgebra B H}
    (ha : a ∈ ⋀[B]^j H) (hb : b ∈ ⋀[B]^m H) : a * b ∈ ⋀[B]^n H := by
  have := Submodule.mul_mem_mul ha hb
  rw [← pow_add, h] at this
  exact this

/-- Left multiplication by the image of `x ∈ ⋀ʲ E`, as a linear map `⋀ᵐ H ⟶ ⋀ⁿ H` for
`j + m = n`. -/
@[ega "III 1.1.7" "more general"]
def wedgeLeftMul (ι : E →ₗ[B] H) {j m n : ℕ} (h : j + m = n) (x : ⋀[B]^j E) :
    ⋀[B]^m H →ₗ[B] ⋀[B]^n H :=
  ((LinearMap.mulLeft B (ExteriorAlgebra.map ι (x : ExteriorAlgebra B E))).comp
    (⋀[B]^m H).subtype).codRestrict (⋀[B]^n H) fun y ↦ mul_mem_of_mem h (map_coe_mem ι x) y.2

/-- In the exterior algebra, `wedgeLeftMul ι h x y` is the product `(⋀ ι) x * y`. -/
@[simp]
theorem coe_wedgeLeftMul (ι : E →ₗ[B] H) {j m n : ℕ} (h : j + m = n) (x : ⋀[B]^j E)
    (y : ⋀[B]^m H) :
    (wedgeLeftMul ι h x y : ExteriorAlgebra B H) =
      ExteriorAlgebra.map ι (x : ExteriorAlgebra B E) * y :=
  rfl

/-- The `k`-th step `F^k ⋀ⁿ H = ∑_{j ≥ k} (⋀ʲ ι)(⋀ʲ E) ∧ ⋀ⁿ⁻ʲ H` of the wedge filtration. -/
def wedgeStep (ι : E →ₗ[B] H) (k n : ℕ) : Submodule B (⋀[B]^n H) :=
  ⨆ (j : ℕ) (m : ℕ) (h : j + m = n) (_ : k ≤ j) (x : ⋀[B]^j E),
    LinearMap.range (wedgeLeftMul ι h x)

end exteriorPower
