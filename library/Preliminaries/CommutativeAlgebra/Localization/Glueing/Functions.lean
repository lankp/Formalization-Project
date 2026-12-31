/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/Glueing/Functions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# The map given by a family of elements

## Main definitions

* `toPiSMul`: for elements `f 1, …, f n` of `R` and an `R`-module `M`, the map `M → ∏_i M`,
  `m ↦ (f_i m)_i`.

## References

* [Stacks Project, Tag 00EJ](https://stacks.math.columbia.edu/tag/00EJ)
* [Stacks Project, Tag 0565](https://stacks.math.columbia.edu/tag/0565)
-/

@[expose] public section

variable (R : Type*) [CommRing R] (n : ℕ) (f : Fin n → R)

/-! ### The two-element case, in product form -/

variable {R}

variable (R)

/-! ### Localizations of a module away from the elements `f i` -/

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The map `Φ : M → ∏_{i} M`, `Φ(m) = (f_1 m, ..., f_n m)`. -/
def toPiSMul (n : ℕ) (f : Fin n → R) : M →ₗ[R] (Fin n → M) :=
  LinearMap.pi (fun i ↦ (f i) • LinearMap.id)

/-- `toPiSMul` is injective iff no nonzero element of `M` is annihilated by all the `f i`. -/
theorem toPiSMul_injective_iff
    (n : ℕ) (f : Fin n → R) :
    Function.Injective (toPiSMul (M := M) n f) ↔
      (∀ m : M, (∀ i, (f i) • m = (0 : M)) → m = 0) := by
  simp [injective_iff_map_eq_zero, funext_iff, toPiSMul]
