/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/ReducedFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Flat ring maps with reduced fibres

## Main results

* `isReduced_of_flat_of_isReduced_fiber`: let `R → S` be a flat map of Noetherian rings. If `R` and
  all fibre rings `κ(𝔭) ⊗_R S` are reduced, then `S` is reduced.
* `DCAG.Flatness.ReducedFibreAscent.isReduced_of_flat_of_forall_isReduced_fiber`: it suffices to
  take the fibres at finitely many primes of `R` with intersection zero.

## References

* [StacksProject 0C21](https://stacks.math.columbia.edu/tag/0C21)

## Tags

reduced ring, flat ring map, fibre ring, ascent, minimal prime, Noetherian ring
-/

@[expose] public section

universe u v w

namespace DCAG.Flatness.ReducedFibreAscent

open scoped TensorProduct

/-- If `R → T` is injective and `A` is a flat `R`-algebra with `A ⊗[R] T` reduced, then `A` is
reduced. -/
theorem isReduced_left_of_tensor {R A T : Type*} [CommSemiring R] [CommRing A]
    [CommRing T] [Algebra R A] [Algebra R T] [Module.Flat R A]
    (h : Function.Injective (algebraMap R T)) [IsReduced (A ⊗[R] T)] : IsReduced A :=
  isReduced_of_injective (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := T))
    (Algebra.TensorProduct.includeLeft_injective h)

/-- For a finite family of `R`-algebras `B i`, if every `A ⊗[R] B i` is reduced, then
`A ⊗[R] (∀ i, B i)` is reduced. -/
theorem isReduced_tensorProduct_pi {R A : Type*} {ι : Type*} (B : ι → Type*)
    [CommSemiring R] [CommRing A] [Algebra R A] [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    [Finite ι] [∀ i, IsReduced (A ⊗[R] B i)] : IsReduced (A ⊗[R] (∀ i, B i)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  exact isReduced_of_injective (Algebra.TensorProduct.piRight R R A B) (AlgEquiv.injective _)

/-- Let `S` be a flat `R`-algebra and `p : ι → Ideal R` a finite family of primes of `R` whose
intersection is zero. If every fibre ring `κ(p i) ⊗_R S` is reduced, then `S` is reduced. -/
theorem isReduced_of_flat_of_forall_isReduced_fiber {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] {ι : Type w} [Finite ι] (p : ι → Ideal R)
    [hp : ∀ i, (p i).IsPrime] (hzero : ∀ r : R, (∀ i, r ∈ p i) → r = 0)
    (hred : ∀ i, IsReduced ((p i).Fiber S)) : IsReduced S := by
  have hinj : Function.Injective (algebraMap R (∀ i, (p i).ResidueField)) :=
    (injective_iff_map_eq_zero _).mpr fun r hr ↦ hzero r fun i ↦
      Ideal.algebraMap_residueField_eq_zero.mp (congrFun hr i)
  have : ∀ i, IsReduced (S ⊗[R] (p i).ResidueField) := fun i ↦ by
    have := hred i
    exact isReduced_of_injective (Algebra.TensorProduct.comm R S (p i).ResidueField)
      (AlgEquiv.injective _)
  have := isReduced_tensorProduct_pi (R := R) (A := S) fun i ↦ (p i).ResidueField
  exact isReduced_left_of_tensor hinj

/-- In a reduced commutative ring, an element lying in every minimal prime is zero. -/
theorem eq_zero_of_forall_mem_minimalPrimes {R : Type*} [CommRing R] [IsReduced R] {r : R}
    (hr : ∀ q ∈ minimalPrimes R, r ∈ q) : r = 0 := by
  have hmem : r ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.2 hr
  rw [show minimalPrimes R = (⊥ : Ideal R).minimalPrimes from rfl, Ideal.sInf_minimalPrimes,
    Ideal.radical_bot_of_isReduced] at hmem
  simpa using hmem

/-- Let `R → S` be a flat ring map of Noetherian rings. If `R` is reduced and every fibre ring
`κ(𝔭) ⊗_R S` is reduced, then `S` is reduced. See also [EGA, IV 3.3.5], [EGA, IV 11.3.13]. -/
@[stacks 0C21]
theorem _root_.isReduced_of_flat_of_isReduced_fiber {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S]
    [IsReduced R] (hfibre : ∀ (p : Ideal R) [p.IsPrime], IsReduced (p.Fiber S)) :
    IsReduced S := by
  have : Finite {q : Ideal R // q ∈ minimalPrimes R} :=
    (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  exact isReduced_of_flat_of_forall_isReduced_fiber (S := S)
    (ι := {q : Ideal R // q ∈ minimalPrimes R}) Subtype.val
    (hp := fun i ↦ Ideal.IsMinimalPrime.isPrime i.2)
    (fun r hr ↦ eq_zero_of_forall_mem_minimalPrimes fun q hq ↦ hr ⟨q, hq⟩)
    (fun i ↦ @hfibre i.1 (Ideal.IsMinimalPrime.isPrime i.2))

end DCAG.Flatness.ReducedFibreAscent
