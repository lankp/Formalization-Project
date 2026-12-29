/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AffineBlowup/Valuation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.ReesAlgebra
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Preliminaries.Tags.StacksAttribute

/-!
# A valuation ring dominating a local domain as a union of affine blowups

Throughout, `(R, 𝔪)` is a local domain: a commutative integral domain that is
also a local ring, with unique maximal ideal `𝔪`. Let `K = Frac R` be its
fraction field, encoded by `IsFractionRing R K`, with `R` regarded as a subring of
`K` via `r ↦ r / 1`.

The main case `𝔪 ≠ 0` states: if `R ⊂ A ⊂ K` is a valuation ring dominating `R`,
then `A` is the directed union of those affine blowup algebras `R[I/a]`, realized
as subrings of `K`, for which

1. `a ∈ I ⊆ 𝔪`,
2. `I` is finitely generated,
3. the fibre ring of `R → R[I/a]` at `𝔪` is nonzero, and
4. `R[I/a] ⊆ A`.

The degenerate field case `𝔪 = 0` is stated separately: there `A = R = K`.

## Conventions

The blowup algebra `Bl_I(R) = ⊕_{n ≥ 0} Iⁿ`, with `Iⁿ` in degree `n`, is
Mathlib's `reesAlgebra I`, the `R`-subalgebra of `R[X]` of polynomials `∑ aᵢ Xⁱ`
with `aᵢ ∈ Iⁱ`.

The affine blowup algebra `R[I/a]` is modelled as the `R`-subalgebra
`{y ∈ R_a | ∃ n x, x ∈ Iⁿ ∧ y aⁿ = x}` of the localization
`R_a = Localization.Away a`. This is faithful in the degenerate case: for `a = 0`
the ring `Localization.Away 0` is the zero ring, since `0` is a unit there, so
`R[I/0]` is the zero ring, as in the source.

For `a ≠ 0` the element `a` is a nonzerodivisor and `R[I/a] → K` is injective; its
image is recorded as the subring `affineBlowupImage I a = {x/aⁿ ∈ K | x ∈ Iⁿ}` of
`K`, and the union theorem is phrased in terms of these subrings of `K`.

The fibre ring of `R → R[I/a]` at `𝔪` is nonzero exactly when the extension
`𝔪 · R[I/a]` is a proper ideal, that is `(𝔪).map (algebraMap R R[I/a]) ≠ ⊤`. For
`a = 0` the algebra is the zero ring and the condition fails, so condition (3)
genuinely excludes the members with `a = 0`.

That `A` dominates `R` means `R ⊆ A` and `𝔪 ⊆ 𝔪_A`, expressed concretely as: the
image of `R` in `K` is a subring of `A`, and every element of `𝔪` maps to a
non-unit of `A`. A valuation ring is a term of `ValuationSubring K`, so that for
every nonzero `x : K` either `x ∈ A` or `x⁻¹ ∈ A`.

The assertion that one may take `(L, c) = (IJ, ab)` as an explicit common
refinement is stated through the predicate `IsAdmissiblePair`, applied to the
displayed pairs `(I, a)` and `(J, b)` and concluding it for the displayed product
pair `(I J, a b)`; it is the displayed pairs themselves that are assumed to satisfy
(1)–(4). Since `IsAdmissiblePair` includes the nonzero-fibre condition, all such
pairs have `a ≠ 0`, so `affineBlowupImage` is only ever applied to nonzero
denominators.
-/

@[expose] public section

namespace DCAG.AffineBlowup

open Localization

variable {R : Type*} [CommRing R]

/-- **Definition 4 (affine blowup algebra `R[I/a]`).** For an ideal `I` and
`a ∈ I`, the affine blowup algebra `R[I/a]`, realized as an honest `R`-subalgebra
of the localization `R_a = Localization.Away a`:
`R[I/a] = { y ∈ R_a : ∃ n x, x ∈ Iⁿ ∧ y · aⁿ = x }`.

This is faithful including the degenerate case `a = 0`: then `R_a` is the zero
ring, so `R[I/a]` is the zero ring (`affineBlowupAlgebra_subsingleton_of_zero`). -/
noncomputable def affineBlowupAlgebra (I : Ideal R) (a : R) (ha : a ∈ I) :
    Subalgebra R (Localization.Away a) where
  carrier := { y | ∃ (n : ℕ) (x : R), x ∈ I ^ n ∧
      y * (algebraMap R (Localization.Away a) a) ^ n = algebraMap R (Localization.Away a) x }
  one_mem' := ⟨0, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  mul_mem' := by
    rintro p q ⟨n, x, hx, hpx⟩ ⟨m, z, hz, hqz⟩
    refine ⟨n + m, x * z, by rw [pow_add]; exact Ideal.mul_mem_mul hx hz, ?_⟩
    rw [map_mul, pow_add]
    calc p * q * ((algebraMap R (Localization.Away a) a) ^ n
          * (algebraMap R (Localization.Away a) a) ^ m)
        = (p * (algebraMap R (Localization.Away a) a) ^ n)
            * (q * (algebraMap R (Localization.Away a) a) ^ m) := by ring
      _ = (algebraMap R (Localization.Away a) x) * (algebraMap R (Localization.Away a)
          z) := by rw [hpx, hqz]
  add_mem' := by
    rintro p q ⟨n, x, hx, hpx⟩ ⟨m, z, hz, hqz⟩
    have ham : a ^ m ∈ I ^ m := Ideal.pow_mem_pow ha m
    have han : a ^ n ∈ I ^ n := Ideal.pow_mem_pow ha n
    refine ⟨n + m, x * a ^ m + z * a ^ n, ?_, ?_⟩
    · refine Ideal.add_mem _ ?_ ?_
      · rw [pow_add]; exact Ideal.mul_mem_mul hx ham
      · rw [pow_add, mul_comm (I ^ n)]; exact Ideal.mul_mem_mul hz han
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
      calc (p + q) * ((algebraMap R (Localization.Away a) a) ^ n
            * (algebraMap R (Localization.Away a) a) ^ m)
          = (p * (algebraMap R (Localization.Away a) a) ^ n) * (algebraMap R (Localization.Away a)
              a) ^ m
            + (q * (algebraMap R (Localization.Away a) a) ^ m)
              * (algebraMap R (Localization.Away a) a) ^ n := by ring
        _ = (algebraMap R (Localization.Away a) x) * (algebraMap R (Localization.Away a) a) ^ m
            + (algebraMap R (Localization.Away a) z)
              * (algebraMap R (Localization.Away a) a) ^ n := by rw [hpx, hqz]
  algebraMap_mem' := by
    intro r
    exact ⟨0, r, by simp, by simp⟩

/- The five `@[nolint unusedArguments]` attributes below are deliberate. The standing
setting of Stacks Tags 052M and 053I is a local *domain* `R` with *fraction field* `K`,
so `[IsDomain R]` and `[IsFractionRing R K]` are part of what these statements say,
even where the elaborated proof term happens not to mention them. Stripping them would
drift the statements away from the source and would cascade into the tagged
`stacks052M_main`, generalising a tagged entity as a side effect of a lint fix. -/

/-! ### Decomposition of the main theorem `stacks052M_main` (`𝔪 ≠ 0`)

The 4-way conjunction is split into four named sub-lemmas, one per conjunct:
`stacks052M_C1_nonempty` (nonemptiness), `stacks052M_C3_refinement` (the explicit
product-pair common refinement), `stacks052M_C2_directed` (abstract directedness,
*derived from C3*), and `stacks052M_C4_union` (directed union `= A`). The genuine
mathematical crux is the reverse direction of C4 (every `x ∈ A` lies in some
admissible blowup), which is isolated as `stacks052M_C4_reverse`.

A small shared helper `exists_nonzero_mem_maximalIdeal` produces a nonzero
`a₀ ∈ 𝔪` from `𝔪 ≠ 0`; it powers both C1 and the `I ⊆ 𝔪` arrangement in the C4
crux. -/

end DCAG.AffineBlowup
