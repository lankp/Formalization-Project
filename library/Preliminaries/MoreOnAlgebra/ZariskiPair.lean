/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/ZariskiPair.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Preliminaries.CommutativeAlgebra.Jacobson.Criteria
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Preliminaries.Tags.StacksAttribute

/-!
# Zariski pairs

A *Zariski pair* is a pair `(A, I)` consisting of a commutative ring `A` and an ideal `I ⊆ A`
contained in the Jacobson radical of `A`. The predicate is `IsContainedInJacobson`.

## Main results

* `isJacobsonRing_of_isContainedInJacobson_of_isLocalization_away`: a Noetherian Zariski pair
  localizes away from an element of its ideal to a Jacobson ring.

## References

* [Stacks: Tag 0ELX](https://stacks.math.columbia.edu/tag/0ELX)
-/

@[expose] public section

add_to_stacks 0ELY "A Zariski pair is a pair `(A, I)` with `I` contained in the Jacobson radical
of `A`; the ambient ring is determined by the type of the ideal." IsContainedInJacobson

universe u v w x

open Polynomial

/-- The quotient has dimension at least two. -/
private theorem two_le_ringKrullDim_quotient {A : Type u} [CommRing A] [IsNoetherianRing A]
    {P : Ideal A} (hP : P.IsPrime) {Q : Ideal A} (hPQ : P < Q) {mb : Ideal (A ⧸ P)}
    [IsDomain (A ⧸ P)] (hQb : (Q.map (Ideal.Quotient.mk P)).IsPrime) (hmb : mb.IsMaximal)
    (hQbmb : (Q.map (Ideal.Quotient.mk P)) < mb) : 2 ≤ ringKrullDim (Localization.AtPrime mb) := by
  let B : Type u := A ⧸ P
  let Qb : Ideal B := Q.map (Ideal.Quotient.mk P)
  let C : Type u := Localization.AtPrime mb
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height mb C]
  have hbotQ : (⊥ : Ideal B) < Qb := by
    rw [bot_lt_iff_ne_bot]
    intro e
    have : Q = P := by
      change Ideal.map (Ideal.Quotient.mk P) Q = ⊥ at e
      rw [← Ideal.comap_map_mk hPQ.le, e]
      ext a
      simp [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem]
    exact hPQ.ne' this
  have h1 : 1 ≤ Qb.height := by
    have := Ideal.height_strict_mono_of_isPrime_of_isPrime hbotQ
    exact Order.one_le_iff_pos.mpr (by simpa using this)
  have h2 := Ideal.height_strict_mono_of_isPrime_of_isPrime hQbmb
  have h2' : Qb.height + 1 ≤ mb.height :=
    (ENat.add_one_le_iff (Qb.height_ne_top hQb.ne_top)).2 h2
  have hnat : (2 : ℕ∞) ≤ mb.height := calc
    (2 : ℕ∞) = 1 + 1 := rfl
    _ ≤ 1 + Qb.height := add_le_add_right h1 1
    _ = Qb.height + 1 := add_comm _ _
    _ ≤ mb.height := h2'
  exact WithBot.coe_le_coe.mpr hnat

/-- If `P < Q < m` are primes of a Noetherian ring `A`, then `A ⧸ P` has a local ring of dimension
at least two. -/
private theorem exists_two_le_ringKrullDim_localization_quotient {A : Type u} [CommRing A]
    [IsNoetherianRing A] {P Q m : Ideal A} [P.IsPrime] (hQ : Q.IsPrime) (hm : m.IsMaximal)
    (hPQ : P < Q) (hQm : Q < m) :
    ∃ (n : Ideal (A ⧸ P)) (_ : n.IsPrime), 2 ≤ ringKrullDim (Localization.AtPrime n) := by
  have hmb : (m.map (Ideal.Quotient.mk P)).IsMaximal :=
    hm.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by simpa [Ideal.mk_ker] using hPQ.le.trans hQm.le)
  refine ⟨_, hmb.isPrime, two_le_ringKrullDim_quotient ‹_› hPQ
    (Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by simpa [Ideal.mk_ker] using hPQ.le)) hmb ((Ideal.map_mono hQm.le).lt_of_ne fun e ↦ ?_)⟩
  apply hQm.ne
  rw [← Ideal.comap_map_mk hPQ.le, ← Ideal.comap_map_mk (hPQ.le.trans hQm.le), e]

/-- If a local ring of `A ⧸ P` has dimension at least two and `f ∉ P`, then infinitely many primes
over `P` do not contain `f`. -/
private theorem infinite_primes_over_of_two_le_ringKrullDim {A : Type u} [CommRing A]
    [IsNoetherianRing A] {P : Ideal A} [P.IsPrime] {f : A} (hf : f ∉ P) (n : Ideal (A ⧸ P))
    [n.IsPrime] (hn : 2 ≤ ringKrullDim (Localization.AtPrime n)) :
    {Q : PrimeSpectrum A | P ≤ Q.asIdeal ∧ f ∉ Q.asIdeal}.Infinite := by
  let C := Localization.AtPrime n
  let x : C := algebraMap (A ⧸ P) C (Ideal.Quotient.mk P f)
  have hx : x ≠ 0 := fun h ↦ hf <| Ideal.Quotient.eq_zero_iff_mem.mp <|
    IsLocalization.injective C n.primeCompl_le_nonZeroDivisors (h.trans (map_zero _).symm)
  have hinf : ((PrimeSpectrum.basicOpen x : TopologicalSpace.Opens _) : Set _).Infinite :=
    PrimeSpectrum.infinite_of_two_le_ringKrullDim C hn _ (PrimeSpectrum.basicOpen x).isOpen
      ⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa using hx⟩
  have hinj : Function.Injective (PrimeSpectrum.comap (Ideal.Quotient.mk P) ∘
      PrimeSpectrum.comap (algebraMap (A ⧸ P) C)) :=
    (PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective).comp
      (PrimeSpectrum.localization_comap_injective C n.primeCompl)
  refine (hinf.image hinj.injOn).mono ?_
  rintro _ ⟨r, hr, rfl⟩
  refine ⟨fun a ha ↦ ?_, hr⟩
  change algebraMap (A ⧸ P) C (Ideal.Quotient.mk P a) ∈ r.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  exact zero_mem _

/-- If infinitely many primes over `p ∩ A` do not contain `f`, then infinitely many primes of `A_f`
contain `p`. -/
private theorem infinite_primes_over_of_infinite_under {A : Type u} [CommRing A] (f : A)
    (Af : Type v) [CommRing Af] [Algebra A Af] [IsLocalization.Away f Af] (p : Ideal Af)
    (h : {Q : PrimeSpectrum A | p.under A ≤ Q.asIdeal ∧ f ∉ Q.asIdeal}.Infinite) :
    {q : Ideal Af | p ≤ q ∧ q.IsPrime}.Infinite := by
  have h' : {q : PrimeSpectrum Af | p ≤ q.asIdeal}.Infinite := by
    refine Set.Infinite.of_image (PrimeSpectrum.comap (algebraMap A Af)) (h.mono ?_)
    rintro Q ⟨hpQ, hfQ⟩
    obtain ⟨q, rfl⟩ : Q ∈ Set.range (PrimeSpectrum.comap (algebraMap A Af)) := by
      rw [PrimeSpectrum.localization_away_comap_range Af f]
      exact hfQ
    refine ⟨q, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, ← IsLocalization.map_under (.powers f) Af p]
    exact Ideal.map_le_iff_le_comap.mpr hpQ
  refine (h'.image (f := PrimeSpectrum.asIdeal) fun _ _ _ _ ↦ PrimeSpectrum.ext).mono ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨hq, q.isPrime⟩

/-- A non-maximal prime of a localization of a Noetherian Zariski pair away from an element of
the distinguished ideal is contained in infinitely many primes. -/
private lemma infinite_primes_over_of_not_isMaximal
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    (hI : IsContainedInJacobson I) (f : A) (hf : f ∈ I)
    (Af : Type v) [CommRing Af] [Algebra A Af] [IsLocalization.Away f Af]
    (p : Ideal Af) (hp : p.IsPrime) (hnp : ¬p.IsMaximal) :
    {q : Ideal Af | p ≤ q ∧ q.IsPrime}.Infinite := by
  have hprime := IsLocalization.isPrime_iff_isPrime_disjoint (.powers f) Af
  have hnot {q : Ideal Af} (hq : q.IsPrime) : f ∉ q.under A :=
    Set.disjoint_left.mp ((hprime q).mp hq).2 (Submonoid.mem_powers f)
  obtain ⟨q, hqmax, hpq⟩ := p.exists_le_maximal hp.ne_top
  have hP : (p.under A).IsPrime := ((hprime p).mp hp).1
  have hQ : (q.under A).IsPrime := ((hprime q).mp hqmax.isPrime).1
  have hPQ : p.under A < q.under A :=
    (IsLocalization.orderIsoOfPrime (.powers f) Af).lt_iff_lt.mpr
      (show (⟨p, hp⟩ : {q : Ideal Af // q.IsPrime}) < ⟨q, hqmax.isPrime⟩ from
        hpq.lt_of_ne fun h ↦ hnp (h ▸ hqmax))
  obtain ⟨m, hm, hQm⟩ := (q.under A).exists_le_maximal hQ.ne_top
  have hfm : f ∈ m := Ring.jacobson_le_of_isMaximal m (by
    rw [← Ideal.jacobson_bot]
    exact hI hf)
  obtain ⟨n, _, hn⟩ := exists_two_le_ringKrullDim_localization_quotient hQ hm hPQ
    (hQm.lt_of_ne fun e ↦ hnot hqmax.isPrime (e.symm ▸ hfm))
  exact infinite_primes_over_of_infinite_under f Af p
    (infinite_primes_over_of_two_le_ringKrullDim (hnot hp) n hn)

/-- Stacks 0GED. The localization of a Noetherian ring away from an element of an ideal in
its Jacobson radical is a Jacobson ring. -/
@[stacks 0GED, ega "IV 10.5.8"]
theorem isJacobsonRing_of_isContainedInJacobson_of_isLocalization_away
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    (hI : IsContainedInJacobson I) (f : A) (hf : f ∈ I)
    (Af : Type v) [CommRing Af] [Algebra A Af] [IsLocalization.Away f Af] :
    IsJacobsonRing Af := by
  let _ : IsNoetherianRing Af := IsLocalization.isNoetherianRing (.powers f) Af inferInstance
  apply isJacobsonRing_of_forall_isMaximal_or_infinite_setOf_isPrime Af
  intro p hp
  exact or_iff_not_imp_left.mpr (infinite_primes_over_of_not_isMaximal I hI f hf Af p hp)
