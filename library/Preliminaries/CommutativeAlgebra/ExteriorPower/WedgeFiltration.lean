/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/ExteriorPower/WedgeFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.ExteriorAlgebra.Prod
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The filtration of an exterior power by the wedges with a submodule

Let `ι : E →ₗ[B] H` be a linear map of modules over a commutative ring `B`. The exterior powers of
`H` are filtered by the wedges with the image of `E`:

`F^k ⋀ⁿ H = ∑_{j ≥ k} (⋀ʲ ι)(⋀ʲ E) ∧ ⋀ⁿ⁻ʲ H`.

When `H = E × G` and `ι` is the first inclusion, the decomposition
`⋀ⁿ (E × G) ≅ ⨁_{p + q = n} ⋀ᵖ E ⊗ ⋀^q G` (`exteriorPower.prodEquivDirectSum`) identifies
`F^k ⋀ⁿ H` with the summands with `p ≥ k`, so **the graded piece `F^k / F^{k+1}` is
`⋀ᵏ E ⊗ ⋀ⁿ⁻ᵏ G`**, through `a ⊗ b ↦ (⋀ inl) a ∧ (⋀ inr) b`. An isomorphism `H ≅ E × G` carrying
`ι` to the first inclusion transports this to any split injection `ι`.

This is the linear algebra of the graded pieces of the filtration of [Stacks, Section 0FMK] on an
affine chart, used in the proof of [Stacks, Tag 0FUM]: for a smooth `A`-algebra `B` over `R` the
sequence `0 ⟶ B ⊗_A Ω_{A/R} ⟶ Ω_{B/R} ⟶ Ω_{B/A} ⟶ 0` is split exact.

## Main definitions

* `exteriorPower.wedgeLeftMul`: the map `y ↦ (⋀ ι) x ∧ y`, `⋀ⁿ⁻ʲ H ⟶ ⋀ⁿ H`, for `x ∈ ⋀ʲ E`.
* `exteriorPower.wedgeStep`: the step `F^k ⋀ⁿ H`.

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

/-- **Left multiplication by the image of `x ∈ ⋀ʲ E`**, as a linear map `⋀ᵐ H ⟶ ⋀ⁿ H` for
`j + m = n`. -/
@[ega "III 1.1.7" "more general"]
def wedgeLeftMul (ι : E →ₗ[B] H) {j m n : ℕ} (h : j + m = n) (x : ⋀[B]^j E) :
    ⋀[B]^m H →ₗ[B] ⋀[B]^n H :=
  ((LinearMap.mulLeft B (ExteriorAlgebra.map ι (x : ExteriorAlgebra B E))).comp
    (⋀[B]^m H).subtype).codRestrict (⋀[B]^n H) fun y => mul_mem_of_mem h (map_coe_mem ι x) y.2

/-- In the exterior algebra, `wedgeLeftMul ι h x y` is the product `(⋀ ι) x * y`. -/
@[simp]
theorem coe_wedgeLeftMul (ι : E →ₗ[B] H) {j m n : ℕ} (h : j + m = n) (x : ⋀[B]^j E)
    (y : ⋀[B]^m H) :
    (wedgeLeftMul ι h x y : ExteriorAlgebra B H) =
      ExteriorAlgebra.map ι (x : ExteriorAlgebra B E) * y :=
  rfl

/-- **The `k`-th step `F^k ⋀ⁿ H = ∑_{j ≥ k} (⋀ʲ ι)(⋀ʲ E) ∧ ⋀ⁿ⁻ʲ H` of the wedge filtration.** -/
def wedgeStep (ι : E →ₗ[B] H) (k n : ℕ) : Submodule B (⋀[B]^n H) :=
  ⨆ (j : ℕ) (m : ℕ) (h : j + m = n) (_ : k ≤ j) (x : ⋀[B]^j E),
    LinearMap.range (wedgeLeftMul ι h x)

end exteriorPower

end
