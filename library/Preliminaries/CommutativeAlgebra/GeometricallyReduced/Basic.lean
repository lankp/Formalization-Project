/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyReduced/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Polynomial.Nilpotent
public import Mathlib.RingTheory.PolynomialAlgebra
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Geometrically reduced algebras

## Main definitions

* `GeometricallyReduced`: `K ⊗[k] S` is reduced for every field extension `K/k`.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

/-- `S` is *geometrically reduced over the field `k`* if for every field extension
`K/k`, the `K`-algebra `K ⊗[k] S` is reduced.

We quantify over field extensions `K` lying in a fixed (universe-polymorphic)
universe `w`; the statements below preserve this universe, so the result holds for
field extensions in every universe. -/
@[ega "IV 4.6.17" "special case", ega "IV 4.6.2", ega "IV 6.7.6", sga "1 X 1.1" "special case"]
def GeometricallyReduced (k : Type u) [Field k] (S : Type v) [CommRing S]
    [Algebra k S] : Prop :=
  ∀ (K : Type w) [Field K] [Algebra k K], IsReduced (K ⊗[k] S)

/-- Reducedness transfers backward along a ring isomorphism: if there is a ring
isomorphism `e : A ≃+* B` with `B` reduced, then `A` is reduced.

If `x : A` is nilpotent, say `x ^ n = 0`, then `e x` is nilpotent in `B`, since
`(e x) ^ n = e (x ^ n) = e 0 = 0`; hence `e x = 0` as `B` is reduced, and `x = 0` as `e`
is injective. -/
theorem isReduced_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (hB : IsReduced B) : IsReduced A := by
  constructor
  intro x hx
  exact e.injective (by simpa using (hx.map e.toRingHom).eq_zero)

end
