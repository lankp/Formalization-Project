/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/KrullDimension/FiniteTypeOverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.Tactic.ENatToNat
import Mathlib.RingTheory.KrullDimension.Polynomial

public import Preliminaries.CommutativeAlgebra.NoetherNormalization
public import Preliminaries.CommutativeAlgebra.RegularRing.Dimension
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Dimension of domains of finite type over a field

Let `k` be a field and `S` a domain of finite type over `k` with fraction field `K`.

## Main results

* `ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg`: `dim S = trdeg_k K = dim S_𝔪` for
  every maximal ideal `𝔪`.
* `Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim`: every maximal
  ideal has height `dim S`, and every maximal chain of primes has length `dim S`.

## References

* [Stacks Project, Tag 00OS](https://stacks.math.columbia.edu/tag/00OS)
* [Stacks Project, Tag 00P0](https://stacks.math.columbia.edu/tag/00P0)
-/

universe u v w x

@[expose] public section

namespace DCAG.KrullDimension.TranscendenceDegree

open Cardinal in
/-- If `A` is a domain algebraic over `S` and `R ⊆ S ⊆ A` is a tower of rings with injective
structure maps, then a transcendence degree `n : ℕ` of `S` over `R` is also that of `A`
over `R`. -/
private lemma trdeg_eq_natCast_of_isAlgebraic (R : Type*) (S : Type v) (A : Type w)
    [CommRing R] [Nontrivial R] [CommRing S] [CommRing A] [NoZeroDivisors A] [Algebra R S]
    [Algebra R A] [Algebra S A] [IsScalarTower R S A] [FaithfulSMul R S] [FaithfulSMul S A]
    [Algebra.IsAlgebraic S A] {n : ℕ} (h : Algebra.trdeg R S = n) :
    Algebra.trdeg R A = n := by
  have h' := lift_trdeg_add_eq R S A
  rw [trdeg_eq_zero (R := S) (A := A), lift_zero, add_zero, h] at h'
  exact lift_injective.{v} (by simpa using h'.symm)

/-- A prime ideal of a ring of Krull dimension `n : ℕ∞` has height at most `n`. -/
private lemma height_le_of_ringKrullDim_eq {R : Type*} [CommRing R] {n : ℕ∞}
    (h : ringKrullDim R = n) (I : Ideal R) [I.IsPrime] : I.height ≤ n := by
  have h' := Ideal.height_le_ringKrullDim_of_isPrime (I := I)
  rw [h] at h'
  exact_mod_cast h'

open Polynomial in
/-- If every maximal ideal of a Noetherian Jacobson ring `R` has height `n`, then every maximal
ideal of `R[X]` has height `n + 1`. -/
private lemma height_eq_of_isMaximal_polynomial {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsJacobsonRing R] {n : ℕ} (hR : ∀ p : Ideal R, p.IsMaximal → p.height = n)
    (Q : Ideal R[X]) [Q.IsMaximal] : Q.height = n + 1 := by
  have hq : (Q.comap (C : R →+* R[X])).IsMaximal := isMaximal_comap_C_of_isJacobsonRing Q
  have : Q.LiesOver (Q.comap (C : R →+* R[X])) := ⟨by rw [Ideal.under_def, algebraMap_eq]⟩
  rw [height_eq_height_add_one (Q.comap (C : R →+* R[X])) Q, hR _ hq]

/-- Every maximal ideal of a polynomial ring in `r` variables over a field has height `r`. -/
private lemma height_eq_of_isMaximal_mvPolynomial (k : Type u) [Field k] {r : ℕ}
    (𝔮 : Ideal (MvPolynomial (Fin r) k)) [𝔮.IsMaximal] : 𝔮.height = r := by
  induction r with
  | zero =>
    simpa using height_le_of_ringKrullDim_eq (n := 0)
      (by simp [ringKrullDim_eq_zero_of_field]) 𝔮
  | succ r ih =>
    have e := (MvPolynomial.finSuccEquiv k r).toRingEquiv
    have : (Ideal.map e 𝔮).IsMaximal := Ideal.map_isMaximal_of_equiv e
    rw [← RingEquiv.height_map e 𝔮, height_eq_of_isMaximal_polynomial fun p hp => @ih p hp]
    push_cast
    ring

/-- Every maximal ideal of a Noetherian domain of Krull dimension `r` which is finite and faithful
over the polynomial algebra in `r` variables over a field has height `r`. -/
private lemma height_eq_of_module_finite_mvPolynomial (k : Type u) [Field k] {r : ℕ} {S : Type v}
    [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra (MvPolynomial (Fin r) k) S]
    [Module.Finite (MvPolynomial (Fin r) k) S] [FaithfulSMul (MvPolynomial (Fin r) k) S]
    (hdim : ringKrullDim S = r) (𝔪 : Ideal S) [𝔪.IsMaximal] : 𝔪.height = r := by
  have : Algebra.IsIntegral (MvPolynomial (Fin r) k) S := Algebra.IsIntegral.of_finite _ _
  set 𝔮 : Ideal (MvPolynomial (Fin r) k) := 𝔪.comap (algebraMap _ S)
  have : 𝔮.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal 𝔪
  have : 𝔪.LiesOver 𝔮 := ⟨rfl⟩
  refine le_antisymm (height_le_of_ringKrullDim_eq hdim 𝔪) ?_
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown 𝔮 𝔪,
    height_eq_of_isMaximal_mvPolynomial k 𝔮]
  exact le_self_add

/-- **Stacks 00P0.** Let `k` be a field, let `S` be a finite type `k`-algebra which is a domain,
and let `K` be its field of fractions. Then the Krull dimension of `S` is the transcendence
degree of `K` over `k`, and the local ring of `S` at every maximal ideal has that same
dimension. -/
@[stacks 00P0 "The transcendence degree is compared through `Cardinal.toENat`, the field of
fractions is an abstract `IsFractionRing` and the local ring an abstract
`IsLocalization.AtPrime`.", ega "IV 5.5.8" "special case"]
public theorem _root_.ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg
    (k : Type u) [Field k] (S : Type v) [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] (K : Type w) [Field K] [Algebra S K] [IsFractionRing S K]
    [Algebra k K] [IsScalarTower k S K] :
    ringKrullDim S = (Cardinal.toENat (Algebra.trdeg k K) : WithBot ℕ∞) ∧
      ∀ (𝔪 : Ideal S) [𝔪.IsMaximal] (A : Type x) [CommRing A] [Algebra S A]
          [IsLocalization.AtPrime A 𝔪],
        ringKrullDim A = (Cardinal.toENat (Algebra.trdeg k K) : WithBot ℕ∞) := by
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k S).FG)
  obtain ⟨r, y, -, hinj, hfin, hdim⟩ :=
    exists_finite_inj_aeval_ringKrullDim_eq_of_adjoin_eq_top k t.finite_toSet ht
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have : Algebra.IsAlgebraic S K := IsLocalization.isAlgebraic K (nonZeroDivisors S)
  let inst : Algebra (MvPolynomial (Fin r) k) S := (MvPolynomial.aeval y : _ →ₐ[k] S).toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin r) k) S :=
    IsScalarTower.of_algebraMap_eq fun x => by simp [inst, RingHom.algebraMap_toAlgebra]
  have : Module.Finite (MvPolynomial (Fin r) k) S := hfin
  have : FaithfulSMul (MvPolynomial (Fin r) k) S :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have hS : Algebra.trdeg k S = (r : Cardinal.{v}) :=
    trdeg_eq_natCast_of_isAlgebraic k (MvPolynomial (Fin r) k) S
      (by simp [MvPolynomial.trdeg_of_isDomain])
  have htr : Cardinal.toENat (Algebra.trdeg k K) = (r : ℕ∞) := by
    rw [trdeg_eq_natCast_of_isAlgebraic k S K hS]
    simp
  refine ⟨?_, fun 𝔪 _ A _ _ _ => ?_⟩
  · rw [hdim, htr]
    rfl
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 A, htr,
      height_eq_of_module_finite_mvPolynomial k hdim 𝔪]

end DCAG.KrullDimension.TranscendenceDegree

@[expose] public section

end

namespace DCAG.KrullDimension.Equidimensional

/-- Height grows by at least one at each step of a strictly increasing chain: the height of the
last term is at least the length of the chain plus the height of the first. -/
private lemma length_add_height_head_le_height_last {α : Type*} [Preorder α] (l : LTSeries α) :
    (l.length : ℕ∞) + Order.height l.head ≤ Order.height l.last := by
  have : Nonempty { p : LTSeries α // p.last = l.head } := ⟨RelSeries.singleton _ _, rfl⟩
  rw [Order.height_eq_iSup_last_eq, iSup_subtype', ENat.add_iSup]
  exact iSup_le fun p ↦ by
    simpa [add_comm] using Order.length_le_height_last (p := p.1.smash l p.2)

/-- `Spec` of a surjective ring map, as an order embedding of prime spectra: Mathlib's
`Ideal.primeSpectrumOrderIsoZeroLocusOfSurj` read in the ambient `Spec R`. -/
private noncomputable def comapOrderEmbedding {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) : PrimeSpectrum S ↪o PrimeSpectrum R :=
  (Ideal.primeSpectrumOrderIsoZeroLocusOfSurj f hf rfl).toOrderEmbedding.trans
    (OrderEmbedding.subtype _)

private lemma coe_comapOrderEmbedding {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) :
    (comapOrderEmbedding f hf : PrimeSpectrum S → PrimeSpectrum R) = PrimeSpectrum.comap f := rfl

/-- The image of `Spec` of a surjective ring map is the set of primes containing the kernel, an
upper set, so `Spec` of a surjective ring map takes a covering pair of primes to a covering
pair. -/
private lemma covBy_comap_of_surjective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) {p q : PrimeSpectrum S} (hpq : p ⋖ q) :
    PrimeSpectrum.comap f p ⋖ PrimeSpectrum.comap f q := by
  refine CovBy.image (comapOrderEmbedding f hf) hpq ?_
  have hrange : Set.range (comapOrderEmbedding f hf) =
      PrimeSpectrum.zeroLocus (RingHom.ker f : Set R) := by
    rw [coe_comapOrderEmbedding]
    exact range_comap_of_surjective S f hf
  rw [hrange]
  exact IsUpperSet.ordConnected fun a b hab ha ↦ (PrimeSpectrum.mem_zeroLocus ..).mpr
    (((PrimeSpectrum.mem_zeroLocus ..).mp ha).trans hab)

/-- A polynomial ring in finitely many variables over a field has finite Krull dimension. -/
private lemma finiteRingKrullDim_mvPolynomial (k : Type u) [Field k] (ι : Type*) [Finite ι] :
    FiniteRingKrullDim (MvPolynomial ι k) := by
  rw [finiteRingKrullDim_iff_ne_bot_and_top,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add]
  refine ⟨by simp, ?_⟩
  rw [← WithBot.coe_natCast, ← WithBot.coe_top, ne_eq, WithBot.coe_inj]
  exact ENat.natCast_ne_top _

/-- **Stacks 00P0**, read as a statement about heights: in a finite type domain over a field every
maximal ideal has height the dimension of the ring, since `dim S_𝔪 = dim S`. -/
private lemma ringKrullDim_eq_height_of_isMaximal (k : Type u) [Field k] (T : Type v) [CommRing T]
    [IsDomain T] [Algebra k T] [Algebra.FiniteType k T] (𝔪 : Ideal T) [𝔪.IsMaximal] :
    ringKrullDim T = (𝔪.height : WithBot ℕ∞) := by
  obtain ⟨h₁, h₂⟩ :=
    ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg k T (FractionRing T)
  rw [h₁, ← h₂ 𝔪 (Localization.AtPrime 𝔪),
    IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 (Localization.AtPrime 𝔪)]

/-- **The heart of Stacks 00OS.** Let `S` be a quotient of a regular ring `R` of finite Krull
dimension, along `f`, and let `t` be a chain of primes of `S` all of whose steps are covering
pairs, running from the zero ideal to a prime whose preimage in `R` has the largest possible
height, `dim R`. Then the length of `t` is `dim S`.

Pushing `t` forward to `R` gives `length t + height (f⁻¹ t.head) = dim R` by Stacks 00OR, while an
arbitrary chain of primes of `S` pushed forward gives `length + height (f⁻¹ t.head) ≤ dim R`;
cancelling the finite `height (f⁻¹ t.head)` shows `t` is at least as long as every chain. -/
private lemma length_eq_ringKrullDim_of_covBy {R : Type*} {S : Type*} [CommRing R] [CommRing S]
    [IsRegularRing R] [FiniteRingKrullDim R] (f : R →+* S) (hf : Function.Surjective f)
    (t : RelSeries {(p, q) : PrimeSpectrum S × PrimeSpectrum S | p ⋖ q})
    (hhead : t.head.asIdeal = ⊥)
    (hlast : ((PrimeSpectrum.comap f t.last).asIdeal.height : WithBot ℕ∞) = ringKrullDim R) :
    (t.length : WithBot ℕ∞) = ringKrullDim S := by
  have hB : (PrimeSpectrum.comap f t.last).asIdeal.height
      = t.length + (PrimeSpectrum.comap f t.head).asIdeal.height := by
    simpa using IsRegularRing.height_last_eq_length_add_height_head
      (t.map ⟨PrimeSpectrum.comap f, fun h ↦ covBy_comap_of_surjective f hf h⟩)
  have hfin : (PrimeSpectrum.comap f t.head).asIdeal.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
  have key : ∀ l : LTSeries (PrimeSpectrum S), l.length ≤ t.length := fun l ↦ by
    have h₁ : (l.length : ℕ∞) + (PrimeSpectrum.comap f t.head).asIdeal.height
        ≤ (PrimeSpectrum.comap f l.last).asIdeal.height :=
      calc (l.length : ℕ∞) + (PrimeSpectrum.comap f t.head).asIdeal.height
          ≤ (l.length : ℕ∞) + (PrimeSpectrum.comap f l.head).asIdeal.height := by
            gcongr
            exact Ideal.comap_mono (hhead.trans_le bot_le)
        _ ≤ (PrimeSpectrum.comap f l.last).asIdeal.height := by
            simp only [PrimeSpectrum.height_eq_orderHeight]
            exact length_add_height_head_le_height_last
              (l.map (PrimeSpectrum.comap f) (RingHom.strictMono_comap_of_surjective hf))
    have h₂ : (PrimeSpectrum.comap f l.last).asIdeal.height
        ≤ (PrimeSpectrum.comap f t.last).asIdeal.height := by
      exact TranscendenceDegree.height_le_of_ringKrullDim_eq hlast.symm _
    have h₃ : (l.length : ℕ∞) + (PrimeSpectrum.comap f t.head).asIdeal.height
        ≤ (t.length : ℕ∞) + (PrimeSpectrum.comap f t.head).asIdeal.height := hB ▸ h₁.trans h₂
    exact Nat.cast_le.mp ((WithTop.add_le_add_iff_right hfin).mp h₃)
  refine le_antisymm (Order.LTSeries.length_le_krullDim (t.ofLE fun _ h ↦ CovBy.lt h)) ?_
  exact iSup_le fun l ↦ by exact_mod_cast key l

/-- **Stacks 00OS.** Let `k` be a field and let `S` be a finite type `k`-algebra which is a
domain. Then `dim S = dim S_𝔪 = height 𝔪` for every maximal ideal `𝔪` of `S`, and every maximal
chain of primes of `S` — one starting at a minimal prime, ending at a maximal ideal, and with all
steps covering pairs — has length `dim S`. -/
@[stacks 00OS "`dim(S_𝔪)` is written `𝔪.height`, the Krull dimension of any model of the local
ring at `𝔪`; the source's \"in words\" clause is kept as a second conjunct, a maximal chain of
primes being a `RelSeries` for the covering relation `⋖` on `PrimeSpectrum S` whose head is
minimal and whose last is maximal."]
public theorem
    _root_.Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim
      (k : Type*)
    [Field k] (S : Type*) [CommRing S] [IsDomain S] [Algebra k S] [Algebra.FiniteType k S] :
    (∀ (𝔪 : Ideal S) [𝔪.IsMaximal], ringKrullDim S = (𝔪.height : WithBot ℕ∞)) ∧
      ∀ s : RelSeries {(p, q) : PrimeSpectrum S × PrimeSpectrum S | p ⋖ q},
        IsMin s.head → IsMax s.last → (s.length : WithBot ℕ∞) = ringKrullDim S := by
  refine ⟨fun 𝔪 _ ↦ ringKrullDim_eq_height_of_isMaximal k S 𝔪, fun t hmin hmax ↦ ?_⟩
  -- the presentation `S = k[x_1, …, x_n]/𝔭`
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType k S›
  have hφ : Function.Surjective (f : MvPolynomial (Fin n) k →+* S) := hf
  have := finiteRingKrullDim_mvPolynomial k (Fin n)
  have : t.last.asIdeal.IsMaximal := PrimeSpectrum.isMax_iff.mp hmax
  have : (PrimeSpectrum.comap (f : MvPolynomial (Fin n) k →+* S) t.last).asIdeal.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ hφ
  exact length_eq_ringKrullDim_of_covBy _ hφ t (by simp [hmin.eq_bot])
    (ringKrullDim_eq_height_of_isMaximal k _ _).symm

end DCAG.KrullDimension.Equidimensional

@[expose] public section

namespace Algebra.FiniteType

end Algebra.FiniteType

end
