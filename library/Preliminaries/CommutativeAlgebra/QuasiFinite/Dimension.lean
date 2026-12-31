/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/QuasiFinite/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.QuasiFinite.Basic

/-!
# Heights of primes in a quasi-finite algebra

## Main results

* `Ideal.height_le_height_of_liesOver_of_quasiFiniteAt`: if `S` is quasi-finite over `R` at a prime
  `𝔮` over `𝔭`, then `ht(𝔮) ≤ ht(𝔭)`.

## References

* [Stacks Project, Tag 00PL](https://stacks.math.columbia.edu/tag/00PL)
* [Stacks Project, Tag 00QF](https://stacks.math.columbia.edu/tag/00QF)
-/

@[expose] public section

namespace DCAG.QuasiFinite.HeightBound

/-- The height of an element of `Set.Iic a` is its height in the whole preorder. -/
private lemma height_coe_Iic {α : Type*} [Preorder α] {a : α} (x : Set.Iic a) :
    Order.height (x : α) = Order.height x :=
  (Order.height_eq_of_strictMono _ (Subtype.strictMono_coe _)
    (fun a' b hb ↦ ⟨⟨b, hb.le.trans a'.2⟩, hb, rfl⟩) x).symm

/-- If `f` is strictly monotone on `Set.Iic a`, then the height of `a` is at most that of `f a`. -/
private lemma height_le_height_apply_of_strictMonoOn_Iic {α β : Type*} [Preorder α] [Preorder β]
    (f : α → β) {a : α} (hf : StrictMonoOn f (Set.Iic a)) :
    Order.height a ≤ Order.height (f a) :=
  (height_coe_Iic (⟨a, Set.self_mem_Iic⟩ : Set.Iic a)).trans_le
    (Order.height_le_height_apply_of_strictMono (fun x : Set.Iic a ↦ f x)
      (fun x y h ↦ hf x.2 y.2 h) _)

/-- Let `R → S` be quasi-finite at the prime `Q`. Primes `P < Q` of `S` have `P ∩ R < Q ∩ R`. -/
private lemma under_lt_under_of_lt {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {P Q : Ideal S} [P.IsPrime] [Q.IsPrime] [Algebra.QuasiFiniteAt R Q] (h : P < Q) :
    Ideal.under R P < Ideal.under R Q :=
  lt_of_le_of_ne (Ideal.comap_mono h.le) fun he ↦
    h.ne (Algebra.QuasiFiniteAt.eq_of_le_of_under_eq h.le he)

/-- A prime at which `R → S` is quasi-finite has at most the height of its preimage in `R`. -/
private lemma height_le_height_under_of_quasiFiniteAt {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (Q : Ideal S) [Q.IsPrime] [Algebra.QuasiFiniteAt R Q] :
    Q.height ≤ (Q.under R).height := by
  have hmono : StrictMonoOn (PrimeSpectrum.comap (algebraMap R S))
      (Set.Iic (⟨Q, ‹Q.IsPrime›⟩ : PrimeSpectrum S)) := fun _ _ y hy h ↦
    have : Algebra.QuasiFiniteAt R y.asIdeal := Algebra.QuasiFiniteAt.of_le (Q := Q) hy
    under_lt_under_of_lt h
  simpa [← PrimeSpectrum.height_eq_orderHeight] using
    height_le_height_apply_of_strictMonoOn_Iic _ hmono

/-- Let `𝔮` be a prime of `S` over the prime `𝔭` of `R`. If `R → S` is quasi-finite at `𝔮`, then
`height 𝔮 ≤ height 𝔭`. -/
@[stacks 00QF]
theorem _root_.Ideal.height_le_height_of_liesOver_of_quasiFiniteAt {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (𝔭 : Ideal R) (𝔮 : Ideal S) [𝔭.IsPrime] [𝔮.IsPrime]
    [𝔮.LiesOver 𝔭] [Algebra.QuasiFiniteAt R 𝔮] : 𝔮.height ≤ 𝔭.height := by
  obtain rfl : 𝔭 = 𝔮.under R := Ideal.LiesOver.over
  exact height_le_height_under_of_quasiFiniteAt 𝔮

end DCAG.QuasiFinite.HeightBound
