/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Jacobson/Criteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.DimensionTwoOpens
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# A criterion for Noetherian Jacobson rings

## Main results

* `isJacobsonRing_of_forall_isMaximal_or_infinite_setOf_isPrime`: a Noetherian ring is a Jacobson
  ring if each of its primes is maximal or contained in infinitely many primes.

## References

* [Stacks Project, Tag 00KX](https://stacks.math.columbia.edu/tag/00KX)
* [Stacks Project, Tag 02IG](https://stacks.math.columbia.edu/tag/02IG)
-/

@[expose] public section

namespace DCAG.Jacobson.NoetherianCriterion

/-- A Noetherian local domain in which some nonzero element `x` lies in every nonzero prime ideal
has dimension at most `1`: otherwise `D(x) = {(0)}` would be a finite nonempty open subset of the
spectrum, contradicting Stacks 02IG. -/
private theorem krullDimLE_one_of_isLocalRing_of_forall_mem (A : Type*) [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] [IsDomain A] {x : A} (hx : x ≠ 0)
    (hmem : ∀ q : Ideal A, q.IsPrime → q ≠ ⊥ → x ∈ q) : Ring.KrullDimLE 1 A := by
  refine Ring.krullDimLE_iff.mpr (le_of_not_gt fun h ↦ ?_)
  refine PrimeSpectrum.infinite_of_two_le_ringKrullDim A (Order.succ_le_of_lt h) _
    (PrimeSpectrum.basicOpen x).isOpen ⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa using hx⟩
    ((Set.finite_singleton (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A)).subset fun P hP ↦
      Set.mem_singleton_iff.mpr (PrimeSpectrum.ext ?_))
  by_contra hne
  exact (PrimeSpectrum.mem_basicOpen x P).mp hP (hmem P.asIdeal P.isPrime hne)

/-- A Noetherian domain in which some nonzero element `x` lies in every nonzero prime ideal has
dimension at most `1`: the property passes to the localization at each maximal ideal. -/
private theorem krullDimLE_one_of_forall_mem (A : Type*) [CommRing A]
    [IsNoetherianRing A] [IsDomain A] {x : A} (hx : x ≠ 0)
    (hmem : ∀ q : Ideal A, q.IsPrime → q ≠ ⊥ → x ∈ q) : Ring.KrullDimLE 1 A := by
  refine Ring.krullDimLE_of_isLocalization_maximal (fun P _ ↦ Localization.AtPrime P)
    fun P _ ↦ ?_
  have hinj : Function.Injective (algebraMap A (Localization.AtPrime P)) :=
    IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
  have : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  refine krullDimLE_one_of_isLocalRing_of_forall_mem _
    (x := algebraMap A (Localization.AtPrime P) x) (fun hc ↦ hx (hinj (by simpa using hc)))
    fun Q hQ hQbot ↦ ?_
  refine hmem (Q.under A) inferInstance fun hc ↦ hQbot ?_
  rw [← IsLocalization.map_under P.primeCompl (Localization.AtPrime P) Q, hc, Ideal.map_bot]

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- If some `x ∉ p` lies in every prime strictly containing the prime `p`, then every prime
strictly containing `p` is maximal: `x` is a nonzero element of the Noetherian domain `R ⧸ p`
lying in every nonzero prime, so `dim R ⧸ p ≤ 1`. -/
private theorem isMaximal_of_lt_of_forall_mem {p : Ideal R} [p.IsPrime] {x : R} (hxp : x ∉ p)
    (hx : ∀ q : Ideal R, q.IsPrime → p < q → x ∈ q) {q : Ideal R} (hq : q.IsPrime) (hpq : p < q) :
    q.IsMaximal := by
  have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  have : q.IsPrime := hq
  have hdim : Ring.KrullDimLE 1 (R ⧸ p) := by
    refine krullDimLE_one_of_forall_mem _ (x := Ideal.Quotient.mk p x)
      (by simpa [Ideal.Quotient.eq_zero_iff_mem] using hxp) fun Q hQ hQbot ↦ ?_
    have hle : p ≤ Q.comap (Ideal.Quotient.mk p) := fun y hy ↦ by
      simp [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hy]
    exact hx _ (hQ.comap _) (hle.lt_of_ne fun hc ↦ hQbot <| by
      rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q, ← hc,
        Ideal.map_quotient_self])
  have hQbot : q.map (Ideal.Quotient.mk p) ≠ ⊥ := by
    rw [Ne, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hpq.not_ge
  have hmax := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk p)
    Ideal.Quotient.mk_surjective (K := q.map (Ideal.Quotient.mk p))
    (H := Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim _ hQbot
      (Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hpq.le)))
  rwa [Ideal.comap_map_mk hpq.le] at hmax

/-- Let `p` be a prime of a Noetherian ring and `x ∉ p`. If `x` lies in every prime strictly above
`p`, then `p` is contained in only finitely many primes. -/
private theorem finite_setOf_isPrime_of_forall_mem {p : Ideal R} [p.IsPrime] {x : R} (hxp : x ∉ p)
    (hx : ∀ q : Ideal R, q.IsPrime → p < q → x ∈ q) :
    {q : Ideal R | p ≤ q ∧ q.IsPrime}.Finite := by
  refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing R
    (p ⊔ Ideal.span {x})).insert p).subset ?_
  rintro q ⟨hpq, hq⟩
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact Set.mem_insert _ _
  refine Set.mem_insert_of_mem _ ?_
  obtain ⟨q', hq', hq'q⟩ := Ideal.exists_minimalPrimes_le (I := p ⊔ Ideal.span {x})
    (sup_le hpq (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hx q hq hlt))))
  have hxq' : x ∈ q' := hq'.1.2 (Submodule.mem_sup_right (Ideal.mem_span_singleton_self x))
  have hpq' : p < q' := (le_sup_left.trans hq'.1.2).lt_of_ne fun hc ↦ hxp (hc ▸ hxq')
  exact ((isMaximal_of_lt_of_forall_mem hxp hx hq'.1.1 hpq').eq_of_le hq.ne_top hq'q) ▸ hq'

/-- A Noetherian ring in which every prime ideal is either maximal or contained in infinitely
many prime ideals is a Jacobson ring. -/
@[stacks 00KX,
  ega "IV 10.5.2" "sufficiency",
  ega "IV 10.5.5" "(ii) sufficiency, affine",
  ega "IV 10.4.3" "Artinian, PID clauses"]
theorem _root_.isJacobsonRing_of_forall_isMaximal_or_infinite_setOf_isPrime (R : Type*)
    [CommRing R] [IsNoetherianRing R] (h : ∀ p : Ideal R, p.IsPrime →
      p.IsMaximal ∨ {q : Ideal R | p ≤ q ∧ q.IsPrime}.Infinite) :
    IsJacobsonRing R := by
  rw [isJacobsonRing_iff_prime_eq]
  by_contra hcon
  push Not at hcon
  -- A prime `p` maximal among those with `p.jacobson ≠ p`, and an `x ∈ p.jacobson` with `x ∉ p`.
  obtain ⟨p, ⟨hp, hpjac⟩, hpmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) {I : Ideal R | I.IsPrime ∧ I.jacobson ≠ I} hcon
  have : Ideal.IsPrime p := hp
  obtain ⟨x, hxjac, hxp⟩ := IsConcreteLE.not_le_iff_exists.mp
    (fun hle ↦ hpjac (le_antisymm hle Ideal.le_jacobson))
  -- Every prime `q ⊋ p` has `q.jacobson = q` by maximality of `p`, hence contains `x`.
  have hxq : ∀ q : Ideal R, q.IsPrime → p < q → x ∈ q := fun q hq hpq ↦
    (by_contra fun hne ↦ hpmax q ⟨hq, hne⟩ hpq : q.jacobson = q) ▸
      Ideal.jacobson_mono hpq.le hxjac
  exact (h p hp).resolve_left (fun hm ↦ hpjac (@Ideal.jacobson_eq_self_of_isMaximal _ _ p hm))
    (finite_setOf_isPrime_of_forall_mem hxp hxq)

end DCAG.Jacobson.NoetherianCriterion
