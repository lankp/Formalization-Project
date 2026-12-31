/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIntegral/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Preliminaries.CommutativeAlgebra.FormallySmooth.Field
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.Basic
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Geometrically integral algebras

Let `k` be a field and `S` a `k`-algebra.

## Main definitions

* `Algebra.IsGeometricallyIntegral`: every base change of `Spec S ⟶ Spec k` to a field is an
  integral scheme.
* `GeometricallyIrreducible`: `Spec (S ⊗[k] k')` is irreducible for every field extension `k'/k`.

## Main results

* `Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct`: this says that `S ⊗[k] k'` is a
  domain for every field extension `k'/k`.
* `geometricallyIntegral_iff_irreducible_and_reduced`: `S` is geometrically integral if and only if
  it is geometrically irreducible and geometrically reduced.

## References

* [Stacks Project, Tag 05DX](https://stacks.math.columbia.edu/tag/05DX)
* [Stacks Project, Tag 05DY](https://stacks.math.columbia.edu/tag/05DY)
-/

@[expose] public section

universe u v w

open TensorProduct

section Schemes

open AlgebraicGeometry CategoryTheory CommRingCat

/-- A `k`-algebra `S` is *geometrically integral* if every base change of `Spec S ⟶ Spec k` to a
field is an integral scheme; equivalently, if `S ⊗[k] k'` is a domain for every field extension
`k'/k`. -/
@[stacks 05DX, ega "IV 4.6.2" "affine, special case", sga "6 XII 1.2" "special case"]
abbrev Algebra.IsGeometricallyIntegral (k S : Type u) [Field k] [CommRing S]
    [Algebra k S] : Prop :=
  GeometricallyIntegral (Spec.map (ofHom (algebraMap k S)))

/-- A scheme isomorphic to an integral scheme is integral. -/
instance AlgebraicGeometry.IsIntegral.isClosedUnderIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms (AlgebraicGeometry.IsIntegral (X := ·)) :=
  ⟨fun e h ↦ @AlgebraicGeometry.IsIntegral.of_isIso _ _ h e.hom inferInstance⟩

/-- A `k`-algebra `S` is geometrically integral over `k` if and only if `S ⊗[k] k'` is a domain
for every field extension `k'/k`. -/
theorem Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct
    (k S : Type u) [Field k] [CommRing S] [Algebra k S] :
    Algebra.IsGeometricallyIntegral k S ↔
      ∀ (k' : Type u) [Field k'] [Algebra k k'], IsDomain (S ⊗[k] k') := by
  rw [Algebra.IsGeometricallyIntegral, geometricallyIntegral_iff,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [← affine_isIntegral_iff (.of (S ⊗[k] K))]
  exact ObjectProperty.prop_iff_of_iso _ (pullbackSpecIso k S K)

end Schemes

/-- `S` is *geometrically integral over `k`* if for every field extension `k'/k` the ring
`S ⊗[k] k'` is an integral domain. -/
@[ega "IV 4.6.2" "affine, special case", sga "6 XII 1.2" "special case"]
def GeometricallyIntegral (k : Type u) [Field k] (S : Type v) [CommRing S] [Algebra k S] :
    Prop :=
  ∀ (k' : Type w) [Field k'] [Algebra k k'], IsDomain (S ⊗[k] k')

/-- `S` is *geometrically irreducible over `k`* if for every field extension `k'/k` the space
`Spec(S ⊗[k] k')` is irreducible. -/
@[ega "IV 4.5.2" "(c), special case", ega "IV 4.5.9"]
def GeometricallyIrreducible (k : Type u) [Field k] (S : Type v) [CommRing S] [Algebra k S] :
    Prop :=
  ∀ (k' : Type w) [Field k'] [Algebra k k'], IrreducibleSpace (PrimeSpectrum (S ⊗[k] k'))

/-- A commutative ring is a domain if and only if it is reduced and its spectrum is irreducible. -/
@[ega "I 1.1.13" "reduced rings"]
theorem isDomain_iff_irreducibleSpace_and_isReduced (R : Type*) [CommRing R] :
    IsDomain R ↔ IrreducibleSpace (PrimeSpectrum R) ∧ IsReduced R := by
  refine ⟨fun _ ↦ ⟨PrimeSpectrum.irreducibleSpace, isReduced_of_noZeroDivisors⟩,
    fun ⟨hi, hr⟩ ↦ ?_⟩
  have : (⊥ : Ideal R).IsPrime := by
    rw [← nilradical_eq_bot_iff.mpr hr, show nilradical R = (⊥ : Ideal R).radical from rfl,
      ← PrimeSpectrum.isIrreducible_zeroLocus_iff, PrimeSpectrum.zeroLocus_bot]
    exact hi.isIrreducible_univ
  exact IsDomain.of_bot_isPrime R

/-- A `k`-algebra is geometrically integral if and only if it is geometrically irreducible and
geometrically reduced. -/
@[stacks 05DY,
  ega "IV 4.6.14" "special case",
  ega "IV 4.6.2" "affine, special case",
  sga "3 XIX 2.1" "partial"]
theorem geometricallyIntegral_iff_irreducible_and_reduced
    (k : Type u) [Field k] (S : Type v) [CommRing S] [Algebra k S] :
    (∀ (k' : Type w) [Field k'] [Algebra k k'], IsDomain (S ⊗[k] k')) ↔
      GeometricallyIrreducible.{u, v, w} k S ∧ GeometricallyReduced.{u, v, w} k S :=
  ⟨fun h ↦ ⟨fun k' _ _ ↦ ((isDomain_iff_irreducibleSpace_and_isReduced _).mp (h k')).1,
      fun k' _ _ ↦ isReduced_tensorProduct_comm.mp
        ((isDomain_iff_irreducibleSpace_and_isReduced _).mp (h k')).2⟩,
    fun ⟨hirr, hred⟩ k' _ _ ↦ (isDomain_iff_irreducibleSpace_and_isReduced _).mpr
      ⟨hirr k', isReduced_tensorProduct_comm.mpr (hred k')⟩⟩
