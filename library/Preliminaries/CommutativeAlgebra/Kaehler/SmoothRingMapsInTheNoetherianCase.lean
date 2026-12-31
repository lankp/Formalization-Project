/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Kaehler/SmoothRingMapsInTheNoetherianCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Quotients of local rings

`isLocalRing_quotient`: the quotient of a local ring by a proper ideal is local.

## References

* [StacksProject 02HT](https://stacks.math.columbia.edu/tag/02HT); small extensions are
  [Tag 02HS](https://stacks.math.columbia.edu/tag/02HS) and smoothness at a prime is
  [Tag 00TB](https://stacks.math.columbia.edu/tag/00TB).
* [StacksProject 00IN](https://stacks.math.columbia.edu/tag/00IN), Artin–Rees, which is
  `Ideal.exists_pow_inf_eq_pow_smul`.
-/

@[expose] public section

universe u v

open IsLocalRing

/-- A proper quotient of a local ring is a local ring. -/
theorem isLocalRing_quotient {P : Type*} [CommRing P] [IsLocalRing P] {b : Ideal P}
    (hb : b ≠ ⊤) : IsLocalRing (P ⧸ b) :=
  have : Nontrivial (P ⧸ b) := Submodule.Quotient.nontrivial_iff.mpr hb
  .of_surjective' _ Ideal.Quotient.mk_surjective
