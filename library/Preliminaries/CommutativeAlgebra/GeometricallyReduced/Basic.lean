/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyReduced/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Geometrically reduced algebras

## Main definitions

* `GeometricallyReduced`: `K ⊗[k] S` is reduced for every field extension `K/k`.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

/-- An algebra `S` over a field `k` is *geometrically reduced* if `K ⊗[k] S` is reduced for every
field extension `K/k`, here in a fixed universe `w`. -/
@[ega "IV 4.6.17" "special case", ega "IV 4.6.2", ega "IV 6.7.6", sga "1 X 1.1" "special case"]
def GeometricallyReduced (k : Type u) [Field k] (S : Type v) [CommRing S]
    [Algebra k S] : Prop :=
  ∀ (K : Type w) [Field K] [Algebra k K], IsReduced (K ⊗[k] S)

/-- A ring isomorphic to a reduced ring is reduced. -/
theorem isReduced_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (hB : IsReduced B) : IsReduced A := by
  constructor
  intro x hx
  exact e.injective (by simpa using (hx.map e.toRingHom).eq_zero)
