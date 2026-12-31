/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIrreducible/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Geometrically irreducible algebras

## Main definitions

* `Algebra.IsGeometricallyIrreducible`: an algebra `S` over a field `k` is geometrically irreducible
  if `Spec S ⟶ Spec k` is geometrically irreducible.

## Main results

* `Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct`: this holds
  if and only if `Spec (S ⊗[k] k')` is irreducible for every field extension `k'/k`.

## Implementation notes

The definition is an `abbrev` for Mathlib's `AlgebraicGeometry.GeometricallyIrreducible`, whose
lemmas apply to it. Hence `k`, `S` and `k'` lie in one universe.

## References

* [Stacks Project, Tag 037L](https://stacks.math.columbia.edu/tag/037L)
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory CommRingCat TensorProduct

/-- A `k`-algebra `S` is *geometrically irreducible* if `Spec S ⟶ Spec k` is: `Spec (S ⊗[k] k')` is
irreducible, and so not empty, for every field extension `k'/k`. -/
@[stacks 037L, ega "IV 4.5.2" "special case", ega "IV 4.5.9"]
abbrev Algebra.IsGeometricallyIrreducible (k S : Type u) [Field k] [CommRing S]
    [Algebra k S] : Prop :=
  GeometricallyIrreducible (Spec.map (ofHom (algebraMap k S)))

/-- A `k`-algebra `S` is geometrically irreducible over `k` if and only if the spectrum of
`S ⊗[k] k'` is irreducible for every field extension `k'/k`. -/
theorem Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
    (k S : Type u) [Field k] [CommRing S] [Algebra k S] :
    Algebra.IsGeometricallyIrreducible k S ↔
      ∀ (k' : Type u) [Field k'] [Algebra k k'],
        IrreducibleSpace (PrimeSpectrum (S ⊗[k] k')) := by
  rw [Algebra.IsGeometricallyIrreducible, geometricallyIrreducible_iff,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  refine forall_congr' fun K ↦ ?_
  exact ⟨fun h _ _ ↦ ObjectProperty.prop_of_iso (fun X : Scheme ↦ IrreducibleSpace X)
      (pullbackSpecIso k S K) (h ..),
    fun h _ _ ↦ ObjectProperty.prop_of_iso (fun X : Scheme ↦ IrreducibleSpace X)
      (pullbackSpecIso k S K).symm (h ..)⟩
