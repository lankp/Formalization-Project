/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RegularRing/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic

/-!
# Chains of primes in a regular ring

## Main results

* `IsRegularRing.height_last_eq_length_add_height_head`: every maximal chain of primes from `𝔭` to
  `𝔮` in a regular ring has length `ht(𝔮) - ht(𝔭)`.

## References

* [Stacks Project, Tag 00OR](https://stacks.math.columbia.edu/tag/00OR)
-/

@[expose] public section

namespace DCAG.RegularRing.MaximalChains

/-- A coatom has coheight one. -/
private theorem coheight_eq_one_of_isCoatom {α : Type*} [PartialOrder α] [OrderTop α] {a : α}
    (ha : IsCoatom a) : Order.coheight a = 1 := by
  refine le_antisymm (Order.coheight_le_coe_iff.mpr fun y hy ↦ ?_) ?_
  · simp [ha.2 y hy]
  · simpa using Order.coheight_add_one_le ha.lt_top

/-- If `a ⋖ b`, then `a` has coheight one in `Set.Iic b`. -/
private theorem coheight_Iic_eq_one_of_covBy {α : Type*} [PartialOrder α] {a b : α} (h : a ⋖ b) :
    Order.coheight (⟨a, h.1.le⟩ : Set.Iic b) = 1 :=
  coheight_eq_one_of_isCoatom ⟨fun he ↦ h.1.ne (congrArg Subtype.val he),
    fun c hc ↦ Subtype.ext (eq_of_le_of_not_lt c.2 (h.2 (Subtype.coe_lt_coe.mpr hc)))⟩

/-- A prime `𝔭 ≤ 𝔮` is disjoint from the complement of `𝔮`. -/
private theorem disjoint_primeCompl {R : Type*} [CommRing R] {p q : PrimeSpectrum R} (h : p ≤ q) :
    Disjoint (q.asIdeal.primeCompl : Set R) (p.asIdeal : Set R) :=
  Set.disjoint_compl_left_iff_subset.mpr h

/-- A prime `𝔭 ≤ 𝔮` generates a prime ideal of the localization at `𝔮`. -/
private theorem isPrime_map {R : Type*} [CommRing R] {p q : PrimeSpectrum R} (h : p ≤ q)
    (A : Type*) [CommRing A] [Algebra R A] [IsLocalization.AtPrime A q.asIdeal] :
    (p.asIdeal.map (algebraMap R A)).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint _ _ _ inferInstance (disjoint_primeCompl h)

/-- If `𝔭 ⋖ 𝔮` are primes of `R` and `A` is a localization of `R` at `𝔮`, then `A ⧸ 𝔭A` has
dimension one. -/
private theorem ringKrullDim_quotient_map_eq_one {R : Type*} [CommRing R] {p q : PrimeSpectrum R}
    (h : p ⋖ q) (A : Type*) [CommRing A] [Algebra R A] [IsLocalization.AtPrime A q.asIdeal] :
    ringKrullDim (A ⧸ p.asIdeal.map (algebraMap R A)) = 1 := by
  have key : IsLocalization.AtPrime.primeSpectrumOrderIso A q.asIdeal ⟨_, isPrime_map h.1.le A⟩
      = ⟨p, h.1.le⟩ :=
    Subtype.ext (PrimeSpectrum.ext (SetLike.ext' (by
      rw [IsLocalization.AtPrime.coe_primeSpectrumOrderIso_apply_coe_asIdeal]
      exact congrArg (fun I : Ideal R ↦ (I : Set R))
        (IsLocalization.under_map_of_isPrime_disjoint q.asIdeal.primeCompl A p.isPrime
          (disjoint_primeCompl h.1.le)))))
  rw [← PrimeSpectrum.coheight_eq_ringKrullDim_quotient ⟨_, isPrime_map h.1.le A⟩,
    ← Order.coheight_orderIso (IsLocalization.AtPrime.primeSpectrumOrderIso A q.asIdeal),
    key, coheight_Iic_eq_one_of_covBy h]
  rfl

/-- If `𝔭 ⋖ 𝔮` are primes of `R` and the localization of `R` at `𝔮` is Cohen–Macaulay, then
`height 𝔮 = height 𝔭 + 1`. -/
private theorem height_eq_height_add_one_of_covBy_of_isMaximalCohenMacaulay {R : Type*}
    [CommRing R] {p q : PrimeSpectrum R} (h : p ⋖ q) (A : Type*) [CommRing A] [Algebra R A]
    [IsLocalization.AtPrime A q.asIdeal] [IsNoetherianRing A] [IsLocalRing A]
    (hA : Module.IsMaximalCohenMacaulay A A) : q.asIdeal.height = p.asIdeal.height + 1 := by
  have := isPrime_map h.1.le A
  have key := hA.ringKrullDim_eq_height_add_ringKrullDim_quotient (p.asIdeal.map (algebraMap R A))
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal A,
    IsLocalization.height_map_of_disjoint (S := A) _ _ (disjoint_primeCompl h.1.le),
    ringKrullDim_quotient_map_eq_one h A] at key
  exact_mod_cast key

/-- If `𝔭 ⋖ 𝔮` are primes of a regular ring, then `height 𝔮 = height 𝔭 + 1`. -/
private theorem height_eq_height_add_one_of_covBy {R : Type*} [CommRing R] [IsRegularRing R]
    {p q : PrimeSpectrum R} (h : p ⋖ q) : q.asIdeal.height = p.asIdeal.height + 1 :=
  have := IsRegularRing.isRegularLocalRing_localization (R := R) q.asIdeal
  height_eq_height_add_one_of_covBy_of_isMaximalCohenMacaulay h (Localization.AtPrime q.asIdeal)
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay _).2

/-- A function that increases by one along each covering relation increases by the length along a
chain of covering relations. -/
private theorem apply_last_eq_length_add_apply_head {α : Type*} [Preorder α] {M : Type*}
    [AddCommMonoidWithOne M] {f : α → M} (hf : ∀ a b : α, a ⋖ b → f b = f a + 1)
    (s : RelSeries {(a, b) : α × α | a ⋖ b}) : f s.last = s.length + f s.head := by
  induction s using RelSeries.inductionOn' with
  | singleton a => simp
  | snoc s a ha ih =>
    rw [RelSeries.last_snoc, hf _ _ ha, ih, RelSeries.head_snoc, RelSeries.snoc_length]
    push_cast
    exact add_right_comm _ _ _

/-- In a regular ring, every maximal chain of primes from `𝔭` to `𝔮` has length
`height 𝔮 - height 𝔭`. -/
@[stacks 00OR]
theorem _root_.IsRegularRing.height_last_eq_length_add_height_head {R : Type*} [CommRing R]
    [IsRegularRing R] (s : RelSeries {(p, q) : PrimeSpectrum R × PrimeSpectrum R | p ⋖ q}) :
    s.last.asIdeal.height = s.length + s.head.asIdeal.height :=
  apply_last_eq_length_add_apply_head
    (f := fun x : PrimeSpectrum R ↦ x.asIdeal.height)
    (fun _ _ hab ↦ height_eq_height_add_one_of_covBy hab) s

end DCAG.RegularRing.MaximalChains
