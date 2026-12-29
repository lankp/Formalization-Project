/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIntegral/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Geometrically integral algebras

Let `k` be a field and `S` a `k`-algebra.

## Main definitions

* `Algebra.IsGeometricallyIntegral`: every base change of `Spec S ⟶ Spec k` to a field is an
  integral scheme.
* `GeometricallyIntegral`: `S ⊗[k] k'` is a domain for every field extension `k'/k`.
* `GeometricallyIrreducible`: `Spec (S ⊗[k] k')` is irreducible for every field extension `k'/k`.

## Main results

* `Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct`: the first two notions agree.
* `geometricallyIntegral_iff_irreducible_and_reduced`: `S` is geometrically integral if and only if
  it is geometrically irreducible and geometrically reduced.

## References

* [Stacks Project, Tag 05DX](https://stacks.math.columbia.edu/tag/05DX)
* [Stacks Project, Tag 05DY](https://stacks.math.columbia.edu/tag/05DY)
-/

@[expose] public section

universe u



@[expose] public section



open AlgebraicGeometry CategoryTheory CommRingCat TensorProduct

/-- A `k`-algebra `S` is **geometrically integral over `k`** if every base change of
`Spec S ⟶ Spec k` along a field-valued point of `Spec k` is an integral scheme, equivalently
if for every field extension `k'/k` the ring `S ⊗[k] k'` is a domain
(`Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct`). -/
@[stacks 05DX, ega "IV 4.6.2" "affine, special case", sga "6 XII 1.2" "special case"]
public abbrev Algebra.IsGeometricallyIntegral (k S : Type u) [Field k] [CommRing S]
    [Algebra k S] : Prop :=
  GeometricallyIntegral (Spec.map (ofHom (algebraMap k S)))

/-- Being an integral scheme is invariant under isomorphism.

This is `AlgebraicGeometry.IsIntegral.of_isIso` packaged as an instance, which is what makes
`AlgebraicGeometry.geometrically_iff_of_isClosedUnderIsomorphisms` and its affine variant
available for `AlgebraicGeometry.GeometricallyIntegral`. It belongs next to
`AlgebraicGeometry.IsIntegral.of_isIso` in Mathlib and should be deleted from here as soon as a
Mathlib version providing it is available. -/
public instance AlgebraicGeometry.IsIntegral.isClosedUnderIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms (AlgebraicGeometry.IsIntegral (X := ·)) :=
  ⟨fun e h => @AlgebraicGeometry.IsIntegral.of_isIso _ _ h e.hom inferInstance⟩

/-- A `k`-algebra `S` is geometrically integral over `k` if and only if `S ⊗[k] k'` is a domain
for every field extension `k'/k`. This is the form the definition takes in the source. -/
public theorem Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct
    (k S : Type u) [Field k] [CommRing S] [Algebra k S] :
    Algebra.IsGeometricallyIntegral k S ↔
      ∀ (k' : Type u) [Field k'] [Algebra k k'], IsDomain (S ⊗[k] k') := by
  rw [Algebra.IsGeometricallyIntegral, geometricallyIntegral_iff,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  refine forall_congr' fun K => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [← affine_isIntegral_iff (.of (S ⊗[k] K))]
  exact ObjectProperty.prop_iff_of_iso _ (pullbackSpecIso k S K)

end
end

@[expose] public section

open TensorProduct

universe u v w

/-- `S` is *geometrically integral over `k`* if for every field extension `k'/k` the ring
`S ⊗[k] k'` is an integral domain. This is Stacks tag 05DX. -/
@[ega "IV 4.6.2" "affine, special case", sga "6 XII 1.2" "special case"]
def GeometricallyIntegral (k : Type u) [Field k] (S : Type v) [CommRing S] [Algebra k S] :
    Prop :=
  ∀ (k' : Type w) [Field k'] [Algebra k k'], IsDomain (S ⊗[k] k')

/-- `S` is *geometrically irreducible over `k`* if for every field extension `k'/k` the
prime spectrum `Spec(S ⊗[k] k')` is an irreducible topological space (and hence in
particular nonempty). This is Stacks tag 037L. -/
@[ega "IV 4.5.2" "(c), special case", ega "IV 4.5.9"]
def GeometricallyIrreducible (k : Type u) [Field k] (S : Type v) [CommRing S] [Algebra k S] :
    Prop :=
  ∀ (k' : Type w) [Field k'] [Algebra k k'], IrreducibleSpace (PrimeSpectrum (S ⊗[k] k'))

/-- Ring-theoretic characterization: a commutative ring `R` is an integral domain iff its
prime spectrum is irreducible and `R` is reduced.

Irreducibility of the spectrum says that the nilradical is prime and reducedness says that the
nilradical is `⊥`, so the two together say that `⊥` is prime. This is the affine counterpart of
`AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced`. -/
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

/-- `S ⊗[k] k'` is reduced if and only if `k' ⊗[k] S` is. -/
private theorem isReduced_tensor_comm_iff (k : Type u) [Field k] (S : Type v) [CommRing S]
    [Algebra k S] (k' : Type w) [Field k'] [Algebra k k'] :
    IsReduced (S ⊗[k] k') ↔ IsReduced (k' ⊗[k] S) :=
  ⟨isReduced_of_ringEquiv (Algebra.TensorProduct.comm k k' S).toRingEquiv,
    isReduced_of_ringEquiv (Algebra.TensorProduct.comm k S k').toRingEquiv⟩

/-- A `k`-algebra `S` is geometrically integral over `k` if and only if it is both
geometrically irreducible and geometrically reduced over `k`. This is Stacks tag 05DY.

`GeometricallyReduced` uses the convention `IsReduced (k' ⊗[k] S)` (extension on the
left). The local statements about `S ⊗[k] k'` (algebra on the left) are interchanged with
these via the canonical ring isomorphism `Algebra.TensorProduct.comm`. -/
@[stacks 05DY,
  ega "IV 4.6.14" "special case",
  ega "IV 4.6.2" "affine, special case",
  sga "3 XIX 2.1" "partial"]
theorem geometricallyIntegral_iff_irreducible_and_reduced
    (k : Type u) [Field k] (S : Type v) [CommRing S] [Algebra k S] :
    GeometricallyIntegral.{u, v, w} k S ↔
      GeometricallyIrreducible.{u, v, w} k S ∧ GeometricallyReduced.{u, v, w} k S :=
  ⟨fun h ↦ ⟨fun k' _ _ ↦ ((isDomain_iff_irreducibleSpace_and_isReduced _).mp (h k')).1,
      fun k' _ _ ↦ (isReduced_tensor_comm_iff k S k').mp
        ((isDomain_iff_irreducibleSpace_and_isReduced _).mp (h k')).2⟩,
    fun ⟨hirr, hred⟩ k' _ _ ↦ (isDomain_iff_irreducibleSpace_and_isReduced _).mpr
      ⟨hirr k', (isReduced_tensor_comm_iff k S k').mpr (hred k')⟩⟩

end
