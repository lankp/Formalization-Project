/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AnalyticallyUnramified/Criteria/NagataDomain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteAlgebra
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.CuttingByNonzerodivisor
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Preliminaries.CommutativeAlgebra.KrullDimension.IntegralExtension
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Serre.Defs

/-!
# Nagata local domains are analytically unramified

## Main results

* `IsAnalyticallyUnramified.of_isNagataRing`: a local domain that is a Nagata ring is analytically
  unramified.

## Implementation notes

The proof is by induction on the dimension. The case of a normal domain uses the criterion for a
nonzerodivisor, and the integral closure is finite.

## References

* [Stacks Project, Tag 0331](https://stacks.math.columbia.edu/tag/0331)
-/

@[expose] public section

namespace DCAG.AnalyticallyUnramified.NagataDomain

universe u
open IsLocalRing TensorProduct

/-- A reduced local ring whose maximal ideal is `⊥` — a field, up to the reducedness already
assumed — is its own completion, so its completion is reduced. -/
private theorem isReduced_adicCompletion_of_maximalIdeal_eq_bot (A : Type*) [CommRing A]
    [IsLocalRing A] [IsReduced A] (hm : maximalIdeal A = ⊥) :
    IsReduced (AdicCompletion (maximalIdeal A) A) := by
  rw [hm]
  have hcoe :
    (algebraMap A (AdicCompletion (⊥ : Ideal A) A) : A → AdicCompletion (⊥ : Ideal A) A) =
      AdicCompletion.of (⊥ : Ideal A) A := by
    funext r
    simp [AdicCompletion.algebraMap_apply]
  have hbij : Function.Bijective (algebraMap A (AdicCompletion (⊥ : Ideal A) A)) := by
    rw [hcoe]
    exact (AdicCompletion.ofLinearEquiv (⊥ : Ideal A) A).bijective
  refine ⟨fun y hy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hbij.surjective y
  obtain ⟨n, hn⟩ := hy
  rw [← map_pow] at hn
  have han : a ^ n = 0 := hbij.injective (by rw [hn, map_zero])
  rw [IsReduced.eq_zero a ⟨n, han⟩, map_zero]

/-- An associated prime of `A ⧸ I` contains `I`. -/
theorem le_of_mem_associatedPrimes {A : Type*} [CommRing A] {I : Ideal A} {p : Ideal A}
    (hp : p ∈ associatedPrimes A (A ⧸ I)) : I ≤ p := by
  refine le_trans ?_ (IsAssociatedPrime.annihilator_le hp)
  rw [Submodule.le_annihilator_iff, eq_bot_iff]
  refine (Submodule.smul_le (R := A) (A := A) (M := A ⧸ I)).mpr fun a ha m _ ↦ ?_
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective m
  rw [Submodule.mem_bot, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right w ha)

/-- In a domain, a prime of height one containing a nonzero element `x` is minimal over `xA`. -/
theorem mem_minimalPrimes_of_height_eq_one {A : Type*} [CommRing A] [IsDomain A] {x : A}
    (hx : x ≠ 0) {p : Ideal A} [p.IsPrime] (hxp : x ∈ p) (hp : p.height = 1) :
    p ∈ (Ideal.span {x}).minimalPrimes := by
  refine ⟨⟨inferInstance, by rwa [Ideal.span_le, Set.singleton_subset_iff]⟩, ?_⟩
  rintro q ⟨hq, hxq⟩ hqp
  by_contra hnle
  have : q.IsPrime := hq
  have : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
  have hlt : q < p := lt_of_le_of_ne hqp fun h ↦ hnle (le_of_eq h.symm)
  have hbq : (⊥ : Ideal A) < q := by
    refine lt_of_le_of_ne bot_le fun h ↦ hx ?_
    have hxq' : x ∈ q := hxq (Ideal.mem_span_singleton_self x)
    rw [← h] at hxq'
    simpa using hxq'
  have h1 : (1 : ℕ∞) ≤ q.height := by
    refine le_trans ?_ (Ideal.height_add_one_le_of_lt_of_isPrime hbq)
    simp
  have h2 : q.height + 1 ≤ p.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hp] at h2
  have h3 : (1 : ℕ∞) + 1 ≤ q.height + 1 := by gcongr
  exact absurd (le_trans h3 h2) (by decide)

private theorem isRegularLocalRing_localization_of_height_eq_one (A : Type u)
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [hN : IsNoetherianRing A]
    (p : Ideal A) [p.IsPrime] (hh : p.height = 1) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have : IsIntegrallyClosed (Localization.AtPrime p) :=
    isIntegrallyClosed_of_isLocalization _ p.primeCompl p.primeCompl_le_nonZeroDivisors
  have hdim : ringKrullDim (Localization.AtPrime p) = 1 := by
    simp [IsLocalization.AtPrime.ringKrullDim_eq_height p, hh]
  have h5 :
    IsNoetherianRing (Localization.AtPrime p) ∧
      IsLocalRing (Localization.AtPrime p) ∧
      IsDomain (Localization.AtPrime p) ∧
      IsIntegrallyClosed (Localization.AtPrime p) ∧
      ringKrullDim (Localization.AtPrime p) = 1 :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, hdim⟩
  have h3 :
    IsRegularLocalRing (Localization.AtPrime p) ∧ ringKrullDim (Localization.AtPrime p) = 1 :=
    ((isDiscreteValuationRing_tfae (Localization.AtPrime p)).out 5 3).mp h5
  exact h3.1

private theorem ringKrullDim_quotient_le_of_mem_associatedPrimes (d : ℕ) (A : Type u)
    [CommRing A]
    (hd : ringKrullDim A ≤ ((d : ℕ) : WithBot ℕ∞) + (1 : ℕ)) (x : A) (hx : x ∈ nonZeroDivisors A)
    (p : Ideal A) (hp : p ∈ associatedPrimes A (A ⧸ Ideal.span {x})) :
    ringKrullDim (A ⧸ p) ≤ ((d : ℕ) : WithBot ℕ∞) := by
  have h1 : ringKrullDim (A ⧸ p) ≤ ringKrullDim (A ⧸ Ideal.span {x}) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor (le_of_mem_associatedPrimes hp))
      (Ideal.Quotient.factor_surjective _)
  have h2 : ringKrullDim (A ⧸ Ideal.span {x}) + 1 ≤ ringKrullDim A :=
    ringKrullDim_quotient_succ_le_of_nonZeroDivisor hx
  refine ENat.WithBot.add_le_add_natCast_right_iff (c := 1) |>.mp ?_
  calc
    ringKrullDim (A ⧸ p) + ((1 : ℕ) : WithBot ℕ∞) ≤
        ringKrullDim (A ⧸ Ideal.span {x}) + ((1 : ℕ) : WithBot ℕ∞) :=
      by gcongr
    _ ≤ ringKrullDim A := by simpa using h2
    _ ≤ ((d : ℕ) : WithBot ℕ∞) + ((1 : ℕ) : WithBot ℕ∞) := by simpa using hd

/-- If Nagata local domains of dimension at most `d` are analytically unramified, then so are the
normal ones of dimension at most `d + 1`. -/
private theorem isAnalyticallyUnramified_of_isIntegrallyClosed (d : ℕ)
    (IH :
      ∀ (B : Type u) [CommRing B] [IsLocalRing B] [IsDomain B],
        IsNagataRing B → ringKrullDim B ≤ ((d : ℕ) : WithBot ℕ∞) → IsAnalyticallyUnramified B)
    (A : Type u) [CommRing A] [IsLocalRing A] [IsDomain A] [IsIntegrallyClosed A]
    (hA : IsNagataRing A) (hd : ringKrullDim A ≤ ((d : ℕ) : WithBot ℕ∞) + (1 : ℕ)) :
    IsAnalyticallyUnramified A := by
  have hN : IsNoetherianRing A := hA.1
  by_cases hm : maximalIdeal A = ⊥
  · exact isReduced_adicCompletion_of_maximalIdeal_eq_bot A hm
  obtain ⟨x, hxm, hx0⟩ := (Submodule.ne_bot_iff _).mp hm
  have hx : x ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hx0
  have h031T :=
    (associatedPrimes_minimal_and_height_eq_one_and_iInf_localization_eq_bot (R := A)
          (FractionRing A)).1
      x hx0
  refine IsAnalyticallyUnramified.of_associatedPrimes_quotient_span_singleton hx hxm ?_ ?_
  · intro p hp
    have : p.IsPrime := hp.1
    exact
      mem_minimalPrimes_of_height_eq_one hx0
        (le_of_mem_associatedPrimes hp (Ideal.mem_span_singleton_self x)) (h031T p hp).2
  · intro p _ _ hp
    have hh : p.height = 1 := (h031T p hp).2
    constructor
    · exact isRegularLocalRing_localization_of_height_eq_one A p hh
    · have : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
      have hdq : ringKrullDim (A ⧸ p) ≤ ((d : ℕ) : WithBot ℕ∞) :=
        ringKrullDim_quotient_le_of_mem_associatedPrimes d A hd x hx p hp
      exact IH (A ⧸ p) (isNagataRing_of_quasiFinite hA) hdq

/-- Let `S` be a finite injective `R`-algebra. If the completions of the local rings of `S` at the
primes over `𝔪` are reduced, then `R` is analytically unramified. -/
private theorem isAnalyticallyUnramified_of_forall_primesOver (R S : Type u) [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    [FaithfulSMul R S]
    (h :
      ∀ q : ((maximalIdeal R).primesOver S),
        IsReduced
          (AdicCompletion (maximalIdeal (Localization.AtPrime q.1)) (Localization.AtPrime q.1))) :
    IsAnalyticallyUnramified R := by
  have : IsLocalization.AtPrime R (maximalIdeal R) :=
    IsLocalization.of_le_isUnit fun _ hx ↦ notMem_maximalIdeal.mp hx
  obtain ⟨e⟩ :=
    AdicCompletion.nonempty_algEquiv_pi_primesOver (S := S) (maximalIdeal R) R
      (fun q ↦ Localization.AtPrime q.1)
  have : IsReduced (S ⊗[R] AdicCompletion (maximalIdeal R) R) :=
    isReduced_of_injective e.toAlgHom (by simpa using e.injective)
  have : Module.Flat R (AdicCompletion (maximalIdeal R) R) := AdicCompletion.flat_of_isNoetherian _
  have h1 :
    Function.Injective ((Algebra.linearMap R S).rTensor (AdicCompletion (maximalIdeal R) R)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (FaithfulSMul.algebraMap_injective R S)
  refine
    isReduced_of_injective
      (Algebra.TensorProduct.includeRight (R := R) (A := S) (B :=
          AdicCompletion (maximalIdeal R) R)).toRingHom
      ?_
  intro y z hyz
  refine (TensorProduct.lid R (AdicCompletion (maximalIdeal R) R)).symm.injective (h1 ?_)
  simp only [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, Algebra.linearMap_apply,
    map_one]
  simpa [Algebra.TensorProduct.includeRight_apply] using hyz

/-- The induction on the dimension: a Nagata local domain of dimension at most `d` is analytically
unramified. -/
private theorem isAnalyticallyUnramified_of_isNagataRing (d : ℕ) (R : Type u) [CommRing R]
    [IsLocalRing R] [IsDomain R]
    (hR : IsNagataRing R) (hd : ringKrullDim R ≤ ((d : ℕ) : WithBot ℕ∞)) :
    IsAnalyticallyUnramified R := by
  induction d generalizing R with
  | zero =>
    have : IsNoetherianRing R := hR.1
    have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr hd
    have : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
    exact
      isReduced_adicCompletion_of_maximalIdeal_eq_bot R
        (Ring.KrullDimLE.eq_maximalIdeal_of_isPrime (⊥ : Ideal R)).symm
  | succ n ih =>
    have : IsNoetherianRing R := hR.1
    let S := integralClosure R (FractionRing R)
    have : Module.Finite R S := hR.isJapaneseRing.finite (FractionRing R)
    have := Module.Finite.finiteType (R := R) S
    have : IsIntegrallyClosed S :=
      integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing R)
    refine isAnalyticallyUnramified_of_forall_primesOver R S fun q ↦ ?_
    have : IsIntegrallyClosed (Localization.AtPrime q.1) :=
      isIntegrallyClosed_of_isLocalization _ q.1.primeCompl q.1.primeCompl_le_nonZeroDivisors
    refine isAnalyticallyUnramified_of_isIntegrallyClosed n (fun C _ _ _ hC hdC ↦ ih C hC hdC)
      (Localization.AtPrime q.1)
      (isNagataRing_of_isLocalization _ q.1.primeCompl _ (isNagataRing_of_quasiFinite hR)) ?_
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q.1]
    exact Ideal.height_le_ringKrullDim_of_isPrime.trans <|
      (Algebra.IsIntegral.ringKrullDim_eq R S).symm.trans_le (by simpa using hd)

/-- A local domain that is a Nagata ring is analytically unramified. -/
@[stacks 0331]
theorem _root_.IsAnalyticallyUnramified.of_isNagataRing {R : Type*} [CommRing R]
    [IsLocalRing R]
    [IsDomain R] (hR : IsNagataRing R) : IsAnalyticallyUnramified R := by
  have : IsNoetherianRing R := hR.1
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim R ≤ ((d : ℕ) : WithBot ℕ∞) := by
    have h1 : ringKrullDim R ≠ ⊤ := ringKrullDim_ne_top
    have h2 : ringKrullDim R ≠ ⊥ := ringKrullDim_ne_bot
    lift ringKrullDim R to ℕ∞ using h2 with y hy
    lift y to ℕ using (by simpa using h1) with n
    exact ⟨n, by simp⟩
  exact isAnalyticallyUnramified_of_isNagataRing d R hR hd

end DCAG.AnalyticallyUnramified.NagataDomain
