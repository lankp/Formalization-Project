/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Depth/FlatFibreAssociatedPrime.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.Depth.RingEquiv
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.FlatBaseChange

@[expose] public section

/-!
# Depth, dimension and associated primes along a flat local homomorphism

The commutative algebra behind the fibrewise study of a flat local homomorphism
`R → S` of Noetherian local rings: how depth is transported along a surjection, how the
Cohen–Macaulay property turns a dimension into a depth, how the dimension of a fibre over a
one-dimensional base stays at most one, and how an associated prime of an `R`-module `M` which is
not the maximal ideal is seen by an associated prime of `S ⊗_R M` which is not the maximal ideal
either.

## Main results

* `DCAG.Depth.isAssociatedPrimeStacks_iff_mem_associatedPrimes`: over a Noetherian ring the
  source's notion of an associated prime (Stacks 00LA) is Mathlib's `associatedPrimes`.

## Implementation notes

Depth is `Module.depth` (Stacks 00LI), the value in `ℕ∞` which is `⊤` exactly when the ideal
saturates the module. Both branches of that definition have to be transported in
`DCAG.CohenMacaulay.BaseFieldExtension.depth_eq_depth_map`: the surjection `f` makes
`rs ↦ rs.map f` a
length-preserving bijection from the `M`-regular sequences inside `I` onto the `N`-regular
sequences inside `I.map f` — surjectivity is what lifts a sequence on the `B`-side back to the
`A`-side, which is `DCAG.CohenMacaulay.BaseFieldExtension.exists_list_map_eq` — and `I • M = M`
holds exactly when `(I.map f) • N = N`.

The Cohen–Macaulay predicate used here is `IsCohenMacaulayLocalRing`, which is by definition an
equality of `Module.depthSup` with the Krull dimension of the support; so the proof of
`ringKrullDim_quotient_eq_depth_of_cohenMacaulay` first replaces `Module.depth` by
`Module.depthSup` (legitimate because the maximal ideal does not saturate a nonzero ring) and then
rewrites the support dimension of `A` over itself as `ringKrullDim A`.

The dimension bound for a fibre is the inequality `ht P ≤ ht p + ht (P / p S)` of Stacks 00OM
(`Ideal.height_le_height_add_of_liesOver`) applied to the local homomorphism
`R ⧸ p → S ⧸ p S` induced by `algebraMap R S`, whose closed fibre is a further quotient of the
closed fibre of `R → S` by `DoubleQuot.quotQuotEquivQuotOfLE`. Heights of maximal ideals are
turned into Krull dimensions by `IsLocalRing.maximalIdeal_height_eq_ringKrullDim`.

For the associated prime, flatness of `S` gives going down
(`Algebra.HasGoingDown.of_flat`), which produces a prime of `S` strictly below `𝔪_S` lying over
`𝔪_R`; a minimal prime of `p S` below it lies over `p`, is associated to `S ⧸ p S`, and hence by
Stacks 0312 (`associatedPrimes.tensorProduct_of_flat`) is associated to `S ⊗_R M`.

## References

* [Stacks, Tag 0338](https://stacks.math.columbia.edu/tag/0338)
* [Stacks, Tag 0DX5](https://stacks.math.columbia.edu/tag/0DX5)
-/

namespace DCAG.Depth

open IsLocalRing RingTheory.Sequence
open scoped TensorProduct

/-- **The source's associated primes are Mathlib's.** Over a Noetherian ring a prime is the
annihilator of a single element of `M` (Stacks 00LA) exactly when it belongs to
`associatedPrimes R M`. -/
theorem isAssociatedPrimeStacks_iff_mem_associatedPrimes {R M : Type*} [CommRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] (p : Ideal R) :
    IsAssociatedPrimeStacks R M p ↔ p ∈ associatedPrimes R M := by
  change _ ↔ IsAssociatedPrime p M
  rw [isAssociatedPrime_iff]
  constructor <;> rintro ⟨hp, m, hm⟩ <;> refine ⟨hp, m, ?_⟩
  · ext r
    rw [← hm, Submodule.mem_colon_singleton, Submodule.mem_colon_span_singleton]
  · ext r
    rw [hm, Submodule.mem_colon_span_singleton, Submodule.mem_colon_singleton]

end DCAG.Depth

end
