/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/Glueing/Functions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Glueing functions

Let `R` be a commutative ring and let `f 1, ..., f n ∈ R` generate the unit ideal of `R`, that is,
`Ideal.span (Set.range f) = ⊤`. For each `i`, `R_{f_i}` denotes `Localization.Away (f i)`, and for
each pair `(i, j)`, `R_{f_i f_j}` denotes `Localization.Away (f i * f j)`. The sequence

  `0 → R --α--> ∏_i R_{f_i} --β--> ∏_{(i,j)} R_{f_i f_j}`

is exact, i.e. `α` is injective and `ker β = im α`. For an `R`-module `M`, the map
`Λ : M → ∏_i M_{f_i}`, `m ↦ (m/1, ..., m/1)`, is injective if and only if the map
`Φ : M → ∏_i M`, `m ↦ (f_1 m, ..., f_n m)`, is injective.

## Main definitions

* `bigLambda` and `bigPhi`: the maps `Λ` and `Φ`.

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

@[expose] public section

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The map `Φ : M → ∏_{i} M`, `Φ(m) = (f_1 m, ..., f_n m)`. -/
def bigPhi (n : ℕ) (f : Fin n → R) : M →ₗ[R] (Fin n → M) :=
  LinearMap.pi (fun i => (f i) • LinearMap.id)

/-- `bigPhi` is injective iff no nonzero element of `M` is annihilated by all the `f i`. -/
theorem bigPhi_injective_iff_commonAnnihilator
    (n : ℕ) (f : Fin n → R) :
    Function.Injective (bigPhi (M := M) n f) ↔
      (∀ m : M, (∀ i, (f i) • m = (0 : M)) → m = 0) := by
  simp [injective_iff_map_eq_zero, funext_iff, bigPhi]
