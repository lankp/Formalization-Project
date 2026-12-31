/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AnalyticallyUnramified/Criteria/CuttingByNonzerodivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.AdicCompletion.AnalyticallyUnramified
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientCompletionMap
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Defs
public import Preliminaries.CommutativeAlgebra.Flat.NonZeroDivisors
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.FlatBaseChange
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support
public import Preliminaries.CommutativeAlgebra.Kaehler.SmoothRingMapsInTheNoetherianCase
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic

/-!
# Analytic unramifiedness by cutting with a nonzerodivisor

## Main results

* `IsAnalyticallyUnramified.of_associatedPrimes_quotient_span_singleton`: a Noetherian local ring
  `R` is analytically unramified if, for a nonzerodivisor `x` of the maximal ideal, `R ⧸ xR` has no
  embedded primes and, at each of its associated primes `𝔭`, `R_𝔭` is regular and `R ⧸ 𝔭` is
  analytically unramified.

## References

* [Stacks Project, Tag 00NP](https://stacks.math.columbia.edu/tag/00NP)
* [Stacks Project, Tag 0311](https://stacks.math.columbia.edu/tag/0311)
* [Stacks Project, Tag 0312](https://stacks.math.columbia.edu/tag/0312)
* [Stacks Project, Tag 032Z](https://stacks.math.columbia.edu/tag/032Z)
* [Stacks Project, Tag 0330](https://stacks.math.columbia.edu/tag/0330)
-/

@[expose] public section

namespace DCAG.AnalyticallyUnramified.CuttingCriterion

open IsLocalRing TensorProduct

/-! ### Reducedness from square-zero elements -/

/-- A commutative ring in which every element with vanishing square is zero is reduced: halving the
nilpotency exponent reduces a nilpotent element to a square-zero one. -/
private theorem isReduced_of_forall_mul_self_eq_zero {A : Type*} [CommRing A]
    (h : ∀ y : A, y * y = 0 → y = 0) : IsReduced A := by
  constructor
  have key : ∀ n : ℕ, ∀ a : A, a ^ n = 0 → a = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 =>
        intro a ha
        rw [pow_zero] at ha
        calc
          a = a * 1 := by ring
          _ = a * 0 := by rw [ha]
          _ = 0 := by ring
      | 1 =>
        intro a ha; simpa using ha
      | (m + 2) =>
        intro a ha
        have hm1 : (m + 3) / 2 < m + 2 := by lia
        have hsq : a ^ ((m + 3) / 2) * a ^ ((m + 3) / 2) = 0 := by
          rw [← pow_add,
            show (m + 3) / 2 + (m + 3) / 2 = (m + 2) + (2 * ((m + 3) / 2) - (m + 2)) by lia,
            pow_add, ha, zero_mul]
        exact ih _ hm1 a (h _ hsq)
  intro a ha
  obtain ⟨n, hn⟩ := ha
  exact key n a hn

/-! ### The completion of a quotient -/

/-- Analytic unramifiedness of `R ⧸ I` says that `R^ ⧸ I R^` is reduced. -/
private theorem analyticallyUnramifiedPrime_of_isAnalyticallyUnramified_quotient {R : Type*}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R) [IsLocalRing (R ⧸ I)]
    (h : IsAnalyticallyUnramified (R ⧸ I)) : AnalyticallyUnramifiedPrime I := by
  obtain ⟨e⟩ := nonempty_ringEquiv_adicCompletion_quotient I
  have : IsReduced (AdicCompletion (maximalIdeal (R ⧸ I)) (R ⧸ I)) := h
  exact isReduced_of_injective e.symm e.symm.injective

/-! ### The associated primes of `R ⧸ xR` are height one, and their localizations are DVRs -/

private theorem exists_isDiscreteValuationRing_of_height_le_one {R : Type*}
    [CommRing R] [IsNoetherianRing R] (p : Ideal R) [p.IsPrime]
    [hdom : IsDomain (Localization.AtPrime p)] (hmne : maximalIdeal (Localization.AtPrime p) ≠ ⊥)
    (hh : p.height ≤ 1) (hcast : ((maximalIdeal (Localization.AtPrime p)).spanFinrank : WithBot ℕ∞)
    = (p.height : WithBot ℕ∞)) :
    ∃ _ : IsDomain (Localization.AtPrime p), IsDiscreteValuationRing (Localization.AtPrime p) := by
  have hsf : (maximalIdeal (Localization.AtPrime p)).spanFinrank ≤ 1 := by
    have h1 : ((maximalIdeal (Localization.AtPrime p)).spanFinrank : ℕ∞) ≤ (1 : ℕ∞) := by
      have h2 : ((maximalIdeal (Localization.AtPrime p)).spanFinrank : ℕ∞) = p.height := by
        exact_mod_cast hcast
      rw [h2]; exact hh
    exact_mod_cast h1
  have hsf1 : (maximalIdeal (Localization.AtPrime p)).spanFinrank = 1 := by
    rcases Nat.lt_or_ge (maximalIdeal (Localization.AtPrime p)).spanFinrank 1 with h1 | h1
    · exfalso
      have h0 : (maximalIdeal (Localization.AtPrime p)).spanFinrank = 0 := by lia
      rw [←
        Submodule.FG.spanRank_eq_iff (maximalIdeal (Localization.AtPrime p)).fg_of_isNoetherianRing
          0] at h0
      exact hmne (Submodule.spanRank_eq_zero_iff_eq_bot.mp h0)
    · lia
  obtain ⟨t, ht⟩ := ((Submodule.spanFinrank_eq_one_iff _).mp hsf1).1
  have htne : t ≠ 0 := by
    intro h
    have hb : (Localization.AtPrime p ∙ (0 : Localization.AtPrime p)) = ⊥ :=
      Submodule.span_singleton_eq_bot.mpr rfl
    rw [h, hb] at ht
    exact hmne ht
  refine ⟨hdom, ?_⟩
  obtain ⟨_, hdvr⟩ :=
    exists_isDiscreteValuationRing_of_span_eq_maximalIdeal (Localization.AtPrime p) t
      (mem_nonZeroDivisors_of_ne_zero htne) ht.symm hmne
  exact hdvr

/-- Let `x` be a nonzerodivisor of a Noetherian ring `R`, and `p` a minimal prime over `xR` with
`R_p` regular. Then `R_p` is a discrete valuation ring. -/
private theorem exists_isDiscreteValuationRing_localization_atPrime {R : Type*} [CommRing R]
    [IsNoetherianRing R] {x : R} (hx : x ∈ nonZeroDivisors R) (p : Ideal R) [p.IsPrime]
    (hpmin : p ∈ (Ideal.span {x}).minimalPrimes)
    (hreg : IsRegularLocalRing (Localization.AtPrime p)) :
    ∃ _ : IsDomain (Localization.AtPrime p), IsDiscreteValuationRing (Localization.AtPrime p) := by
  have := hreg
  have hdom : IsDomain (Localization.AtPrime p) :=
    IsRegularLocalRing.isDomain (Localization.AtPrime p)
  have hxp : x ∈ p := hpmin.1.2 (Ideal.mem_span_singleton_self x)
  -- the image of `x` in `R_p` is nonzero
  have hxA0 : algebraMap R (Localization.AtPrime p) x ≠ 0 := by
    intro h
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ x).mp h
    have hs0 : (s : R) = 0 := (mul_right_mem_nonZeroDivisors_eq_zero_iff hx).mp hs
    exact s.2 (hs0 ▸ p.zero_mem)
  have hmne : maximalIdeal (Localization.AtPrime p) ≠ ⊥ := by
    intro h
    refine hxA0 ?_
    have hmem : algebraMap R (Localization.AtPrime p) x ∈ maximalIdeal (Localization.AtPrime p) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p x).mpr hxp
    rw [h] at hmem
    simpa using hmem
  -- Krull's principal ideal theorem: `p` has height at most one
  have hh : p.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {x}) p hpmin
  have hcast :
    ((maximalIdeal (Localization.AtPrime p)).spanFinrank : WithBot ℕ∞) =
      (p.height : WithBot ℕ∞) := by
    rw [hreg.spanFinrank_maximalIdeal,
      IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]
  exact exists_isDiscreteValuationRing_of_height_le_one p hmne hh hcast

/-! ### The associated primes of `R^ ⧸ xR^` -/

private theorem exists_isDomain_localization_of_isLocalRing_quotient
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {x : R}
    (hx : x ∈ nonZeroDivisors R)
    (hemb : associatedPrimes R (R ⧸ Ideal.span {x}) ⊆ (Ideal.span {x}).minimalPrimes)
    (hp : ∀ (p : Ideal R) [p.IsPrime] [IsLocalRing (R ⧸ p)],
    p ∈ associatedPrimes R (R ⧸ Ideal.span {x}) → IsRegularLocalRing (Localization.AtPrime p) ∧
    IsAnalyticallyUnramified (R ⧸ p)) (q : Ideal (AdicCompletion (maximalIdeal R) R))
    (hq : q ∈ associatedPrimes (AdicCompletion (maximalIdeal R) R)
    (AdicCompletion (maximalIdeal R) R ⧸ Ideal.span
    {algebraMap R (AdicCompletion (maximalIdeal R) R) x}))
    [hN : IsNoetherianRing (AdicCompletion (maximalIdeal R) R)]
    [hflat : Module.Flat R (AdicCompletion (maximalIdeal R) R)]
    (e : (AdicCompletion (maximalIdeal R) R ⧸ Ideal.span
    {(algebraMap R (AdicCompletion (maximalIdeal R) R)) x}) ≃ₗ[AdicCompletion (maximalIdeal R) R]
    (AdicCompletion (maximalIdeal R) R) ⊗[R] (R ⧸ Ideal.span {x})) :
    ∃ _ : q.IsPrime, IsDomain (Localization.AtPrime q) := by
  rw [LinearEquiv.AssociatedPrimes.eq e, ← strictlyAssociatedPrimes_eq_associatedPrimes,
    (strictlyAssociatedPrimes_tensorProduct_of_flat (R := R)
      (S := AdicCompletion (maximalIdeal R) R) (M :=
          R ⧸ Ideal.span {x}) (N := AdicCompletion (maximalIdeal R) R)).2
      inferInstance] at hq
  obtain ⟨p, hpass, hq'⟩ := Set.mem_iUnion₂.mp hq
  -- rewrite the `p`-quotient as an ideal quotient
  have e2 :
    (AdicCompletion (maximalIdeal R) R ⧸
        ((p.map (algebraMap R (AdicCompletion (maximalIdeal R) R))) •
          (⊤ :
            Submodule (AdicCompletion (maximalIdeal R) R)
              (AdicCompletion (maximalIdeal R) R)))) ≃ₗ[AdicCompletion (maximalIdeal R) R]
      (AdicCompletion (maximalIdeal R) R ⧸
        p.map (algebraMap R (AdicCompletion (maximalIdeal R) R))) :=
    Submodule.quotEquivOfEq _ _ (by simp [smul_eq_mul])
  rw [strictlyAssociatedPrimes_eq_associatedPrimes, LinearEquiv.AssociatedPrimes.eq e2] at hq'
  -- unpack the hypotheses at `p`
  have hpp : p.IsPrime := hpass.1
  have hpne : p ≠ ⊤ := hpp.ne_top
  have hploc : IsLocalRing (R ⧸ p) := isLocalRing_quotient hpne
  obtain ⟨hreg, hunr⟩ := hp p hpass
  obtain ⟨hdomp, hdvrp⟩ :=
    exists_isDiscreteValuationRing_localization_atPrime hx p (hemb hpass) hreg
  have := hdomp
  have hAU : AnalyticallyUnramifiedPrime p :=
    analyticallyUnramifiedPrime_of_isAnalyticallyUnramified_quotient p hunr
  obtain ⟨hqp, hqdom, _⟩ := exists_isDiscreteValuationRing_atPrime_of_analyticallyUnramified p hdvrp
    hAU q hq'
  exact ⟨hqp, hqdom⟩

/-- Let `R` and `x` be as in `IsAnalyticallyUnramified.of_associatedPrimes_quotient_span_singleton`.
For every associated prime `q` of `R^ ⧸ xR^` the ring `(R^)_q` is a domain. -/
private theorem exists_isDomain_localization_atPrime_of_mem_associatedPrimes {R : Type*}
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {x : R} (hx : x ∈ nonZeroDivisors R)
    (hemb : associatedPrimes R (R ⧸ Ideal.span {x}) ⊆ (Ideal.span {x}).minimalPrimes)
    (hp :
      ∀ (p : Ideal R) [p.IsPrime] [IsLocalRing (R ⧸ p)],
        p ∈ associatedPrimes R (R ⧸ Ideal.span {x}) →
          IsRegularLocalRing (Localization.AtPrime p) ∧ IsAnalyticallyUnramified (R ⧸ p))
    (q : Ideal (AdicCompletion (maximalIdeal R) R))
    (hq :
      q ∈
        associatedPrimes (AdicCompletion (maximalIdeal R) R)
          (AdicCompletion (maximalIdeal R) R ⧸
            Ideal.span {algebraMap R (AdicCompletion (maximalIdeal R) R) x})) :
    ∃ _ : q.IsPrime, IsDomain (Localization.AtPrime q) := by
  have hN : IsNoetherianRing (AdicCompletion (maximalIdeal R) R) := inferInstance
  have hflat : Module.Flat R (AdicCompletion (maximalIdeal R) R) :=
    AdicCompletion.flat_of_isNoetherian (maximalIdeal R)
  -- identify `R^ ⧸ xR^` with `R^ ⊗_R (R ⧸ xR)`
  have hspan :
    Ideal.span {algebraMap R (AdicCompletion (maximalIdeal R) R) x} =
      (Ideal.span {x}).map (algebraMap R (AdicCompletion (maximalIdeal R) R)) := by
    rw [Ideal.map_span]
    simp
  have e :
    (AdicCompletion (maximalIdeal R) R ⧸
        Ideal.span {(algebraMap R (AdicCompletion (maximalIdeal R) R)) x}) ≃ₗ[
          AdicCompletion (maximalIdeal R) R]
      (AdicCompletion (maximalIdeal R) R) ⊗[R] (R ⧸ Ideal.span {x}) :=
    (Submodule.quotEquivOfEq _ _ hspan).trans
      (Ideal.quotMapEquivTensorQuot (AdicCompletion (maximalIdeal R) R))
  exact exists_isDomain_localization_of_isLocalRing_quotient hx hemb hp q hq e

/-! ### The divisibility step -/

private theorem smul_quotientMk_eq_zero {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {x : R} (y : AdicCompletion (maximalIdeal R) R)
    (q : Ideal (AdicCompletion (maximalIdeal R) R)) [q.IsPrime] (s : ↥q.primeCompl)
    (hs : ↑s * y = 0) :
    (s : AdicCompletion (maximalIdeal R) R) •
      (Ideal.Quotient.mk (Ideal.span {algebraMap R (AdicCompletion (maximalIdeal R) R) x}) y) = 0 :=
      by
  have hkey :
    (s : AdicCompletion (maximalIdeal R) R) •
        (Ideal.Quotient.mk (Ideal.span {algebraMap R (AdicCompletion (maximalIdeal R) R) x})
          y) =
      Ideal.Quotient.mk (Ideal.span {algebraMap R (AdicCompletion (maximalIdeal R) R) x})
        ((s : AdicCompletion (maximalIdeal R) R) * y) :=
    rfl
  rw [hkey, hs, map_zero]

private theorem toPiLocalizedModuleAssociatedPrimes_mk_eq_zero {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {x : R} (hx : x ∈ nonZeroDivisors R)
    (hemb : associatedPrimes R (R ⧸ Ideal.span {x}) ⊆ (Ideal.span {x}).minimalPrimes)
    (hp : ∀ (p : Ideal R) [p.IsPrime] [IsLocalRing (R ⧸ p)],
    p ∈ associatedPrimes R (R ⧸ Ideal.span {x}) → IsRegularLocalRing (Localization.AtPrime p) ∧
    IsAnalyticallyUnramified (R ⧸ p)) (y : AdicCompletion (maximalIdeal R) R) (hy : y * y = 0) :
    (toPiLocalizedModuleAssociatedPrimes (AdicCompletion (maximalIdeal R) R)
      (AdicCompletion (maximalIdeal R) R ⧸ Ideal.span
      {algebraMap R (AdicCompletion (maximalIdeal R) R) x})) (Ideal.Quotient.mk _ y) = 0 := by
  funext ⟨q, hq⟩
  obtain ⟨_, _⟩ := exists_isDomain_localization_atPrime_of_mem_associatedPrimes hx hemb hp q hq
  have h0 : algebraMap (AdicCompletion (maximalIdeal R) R) (Localization.AtPrime q) y = 0 :=
    mul_self_eq_zero.mp (by rw [← map_mul, hy, map_zero])
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ y).mp h0
  exact (IsLocalizedModule.eq_zero_iff q.primeCompl (LocalizedModule.mkLinearMap _ _)).2
    ⟨s, smul_quotientMk_eq_zero y q s hs⟩

/-- Let `x` be as in `IsAnalyticallyUnramified.of_associatedPrimes_quotient_span_singleton`. Then
every `y` in the completion `R^` with `y² = 0` lies in `xR^`. -/
private theorem mem_span_of_mul_self_eq_zero {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {x : R} (hx : x ∈ nonZeroDivisors R)
    (hemb : associatedPrimes R (R ⧸ Ideal.span {x}) ⊆ (Ideal.span {x}).minimalPrimes)
    (hp :
      ∀ (p : Ideal R) [p.IsPrime] [IsLocalRing (R ⧸ p)],
        p ∈ associatedPrimes R (R ⧸ Ideal.span {x}) →
          IsRegularLocalRing (Localization.AtPrime p) ∧ IsAnalyticallyUnramified (R ⧸ p))
    (y : AdicCompletion (maximalIdeal R) R) (hy : y * y = 0) :
    y ∈ Ideal.span {algebraMap R (AdicCompletion (maximalIdeal R) R) x} := by
  have hN : IsNoetherianRing (AdicCompletion (maximalIdeal R) R) := inferInstance
  have hz :
    (toPiLocalizedModuleAssociatedPrimes (AdicCompletion (maximalIdeal R) R)
          (AdicCompletion (maximalIdeal R) R ⧸
            Ideal.span {algebraMap R (AdicCompletion (maximalIdeal R) R) x}))
        (Ideal.Quotient.mk _ y) =
      0 := toPiLocalizedModuleAssociatedPrimes_mk_eq_zero hx hemb hp y hy
  have hker :=
    toPiLocalizedModuleAssociatedPrimes_injective (AdicCompletion (maximalIdeal R) R)
      (AdicCompletion (maximalIdeal R) R ⧸
        Ideal.span {algebraMap R (AdicCompletion (maximalIdeal R) R) x})
  have hy0 :
    (Ideal.Quotient.mk (Ideal.span {algebraMap R (AdicCompletion (maximalIdeal R) R) x}) y) = 0 :=
    hker (by rw [hz, map_zero])
  exact (Ideal.Quotient.eq_zero_iff_mem).mp hy0

/-! ### The main result -/

private theorem exists_eq_mul_of_mul_self_eq_zero {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {x : R} (hx : x ∈ nonZeroDivisors R)
    (hemb : associatedPrimes R (R ⧸ Ideal.span {x}) ⊆ (Ideal.span {x}).minimalPrimes)
    (hp : ∀ (p : Ideal R) [p.IsPrime] [IsLocalRing (R ⧸ p)],
    p ∈ associatedPrimes R (R ⧸ Ideal.span {x}) → IsRegularLocalRing (Localization.AtPrime p) ∧
    IsAnalyticallyUnramified (R ⧸ p))
    (hx' : algebraMap R (AdicCompletion (maximalIdeal R) R) x ∈ nonZeroDivisors
    (AdicCompletion (maximalIdeal R) R)) :
    ∀ y : AdicCompletion (maximalIdeal R) R, y * y = 0 → ∃ z, y =
      algebraMap R (AdicCompletion (maximalIdeal R) R) x * z ∧ z * z = 0 := by
  intro y hy
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (mem_span_of_mul_self_eq_zero hx hemb hp y hy)
  refine
    ⟨z, by
      rw [← hz]; ring, ?_⟩
  have h2 :
    (z * z) *
        (algebraMap R (AdicCompletion (maximalIdeal R) R) x *
          algebraMap R (AdicCompletion (maximalIdeal R) R) x) =
      0 := by
    rw [← hz] at hy; linear_combination hy
  have h3 := (mul_right_mem_nonZeroDivisors_eq_zero_iff (mul_mem hx' hx')).mp h2
  exact h3

private theorem eq_zero_of_mul_self_eq_zero {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {x : R}
    [hN : IsNoetherianRing (AdicCompletion (maximalIdeal R) R)]
    (hxm' : algebraMap R (AdicCompletion (maximalIdeal R) R) x ∈ maximalIdeal
    (AdicCompletion (maximalIdeal R) R)) (core : ∀ y : AdicCompletion (maximalIdeal R) R, y * y =
    0 → ∃ z, y = algebraMap R (AdicCompletion (maximalIdeal R) R) x * z ∧ z * z = 0) :
    ∀ (y : AdicCompletion (maximalIdeal R) R), y * y = 0 → y = 0 := by
  have hpow :
    ∀ (n : ℕ) (y : AdicCompletion (maximalIdeal R) R),
      y * y = 0 → ∃ z, y = algebraMap R (AdicCompletion (maximalIdeal R) R) x ^ n * z := by
    intro n
    induction n with
    | zero =>
      intro y _; exact ⟨y, by ring⟩
    | succ n ih =>
      intro y hy
      obtain ⟨w, hw, hw2⟩ := core y hy
      obtain ⟨z, hz⟩ := ih w hw2
      exact
        ⟨z, by
          rw [hw, hz]; ring⟩
  intro y hy
  have hmem : ∀ n : ℕ, y ∈ (maximalIdeal (AdicCompletion (maximalIdeal R) R)) ^ n := by
    intro n
    obtain ⟨z, hz⟩ := hpow n y hy
    rw [hz]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hxm' n)
  have hbot :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (AdicCompletion (maximalIdeal R) R))
      (maximalIdeal.isMaximal (AdicCompletion (maximalIdeal R) R)).ne_top
  have hy0 : y ∈ (⊥ : Ideal (AdicCompletion (maximalIdeal R) R)) := by
    rw [← hbot, Submodule.mem_iInf]
    exact hmem
  simpa using hy0

/-- Let `(R, 𝔪)` be a Noetherian local ring and `x ∈ 𝔪` a nonzerodivisor. Suppose that every
associated prime `𝔭` of `R ⧸ xR` is minimal over `xR`, that `R_𝔭` is regular, and that `R ⧸ 𝔭` is
analytically unramified. Then `R` is analytically unramified. -/
@[stacks 0330 "for a nonzerodivisor of any ring"]
theorem _root_.IsAnalyticallyUnramified.of_associatedPrimes_quotient_span_singleton
    {R : Type*}
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {x : R} (hx : x ∈ nonZeroDivisors R)
    (hxm : x ∈ maximalIdeal R)
    (hemb : associatedPrimes R (R ⧸ Ideal.span {x}) ⊆ (Ideal.span {x}).minimalPrimes)
    (hp :
      ∀ (p : Ideal R) [p.IsPrime] [IsLocalRing (R ⧸ p)],
        p ∈ associatedPrimes R (R ⧸ Ideal.span {x}) →
          IsRegularLocalRing (Localization.AtPrime p) ∧ IsAnalyticallyUnramified (R ⧸ p)) :
    IsAnalyticallyUnramified R := by
  have hN : IsNoetherianRing (AdicCompletion (maximalIdeal R) R) := inferInstance
  have hflat : Module.Flat R (AdicCompletion (maximalIdeal R) R) :=
    AdicCompletion.flat_of_isNoetherian (maximalIdeal R)
  have hx' :
    algebraMap R (AdicCompletion (maximalIdeal R) R) x ∈
      nonZeroDivisors (AdicCompletion (maximalIdeal R) R) :=
    algebraMap_mem_nonZeroDivisors_of_flat hx
  have hxm' :
    algebraMap R (AdicCompletion (maximalIdeal R) R) x ∈
      maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.mem_map_of_mem _ hxm
  change IsReduced (AdicCompletion (maximalIdeal R) R)
  refine isReduced_of_forall_mul_self_eq_zero ?_
  -- the divisibility step, with the square-zero condition carried along
  have core :
    ∀ y : AdicCompletion (maximalIdeal R) R,
      y * y = 0 → ∃ z, y = algebraMap R (AdicCompletion (maximalIdeal R) R) x * z ∧ z * z = 0 :=
    exists_eq_mul_of_mul_self_eq_zero hx hemb hp hx'
  exact eq_zero_of_mul_self_eq_zero hxm' core

end DCAG.AnalyticallyUnramified.CuttingCriterion
