/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/IntegrallyClosed/Stability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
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
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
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
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Preliminaries.Tags.StacksAttribute

/-!
# Regular rings, products and integral closures are normal

## Main results

* `isNormalRing_of_isRegularRing`: a regular ring is normal.
* `isNormalRing_pi`: a finite product of normal rings is normal.
* `integralClosure_isNormalDomain`: the integral closure of `R` in a normal domain is a normal
  domain.

## References

* [Stacks Project, Tag 034L](https://stacks.math.columbia.edu/tag/034L)
* [Stacks Project, Tag 0567](https://stacks.math.columbia.edu/tag/0567)
* [Stacks Project, Tag 0CYA](https://stacks.math.columbia.edu/tag/0CYA)
-/

@[expose] public section

/-- **A regular ring is normal.** -/
@[stacks 0567,
  ega "II 7.1.6" "more general",
  ega "IV 6.13.1" "special case",
  ega "IV 7.3.9" "(i): (iv) implies (vii)"]
theorem isNormalRing_of_isRegularRing (R : Type*) [CommRing R] [IsRegularRing R] :
    IsNormalRing R := by
  rw [isNormalRing_iff]
  refine isDomain_and_isIntegrallyClosed_atPrime_iff_isRegularLocalRing_and_min_two_le_depth.2
    ⟨fun p _ _ => inferInstance, fun p _ => ?_⟩
  have hCM :=
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      (Localization.AtPrime p)).2
  rw [Module.IsMaximalCohenMacaulay] at hCM
  rw [hCM]
  exact min_le_right _ _

/-- A regular local ring is integrally closed in its fraction field. -/
@[ega "0 17.1.3", ega "IV 6.13.1" "partial"]
lemma isIntegrallyClosed_of_isRegularLocalRing
    (A : Type*) [CommRing A] [IsRegularLocalRing A] : IsIntegrallyClosed A := by
  have := IsRegularLocalRing.isDomain A
  have : IsRegularRing A :=
    ((IsLocalRing.isRegularRing_tfae (R := A)).out 1 3).1 (inferInstance : IsRegularLocalRing A)
  exact IsIntegrallyClosed.of_localization_maximal fun p _ _ =>
    (isNormalRing_iff.1 (isNormalRing_of_isRegularRing A) p).2

/-- A regular domain is integrally closed. -/
theorem IsRegularRing.isIntegrallyClosed (A : Type*) [CommRing A] [IsDomain A]
    [IsRegularRing A] : IsIntegrallyClosed A :=
  IsIntegrallyClosed.of_localization_maximal fun p _ _ =>
    isIntegrallyClosed_of_isRegularLocalRing (Localization.AtPrime p)

end

@[expose] public section

/-! Stacks 00GZ, that a principal ideal domain is normal — integrally closed in its field of
fractions — is a Mathlib instance chain: a PID is a unique factorization domain by
`PrincipalIdealRing.to_uniqueFactorizationMonoid`, and a unique factorization domain is
integrally closed by `UniqueFactorizationMonoid.instIsIntegrallyClosed`. -/

add_to_stacks 00GZ "a principal ideal domain is a unique factorization domain"
  PrincipalIdealRing.to_uniqueFactorizationMonoid
add_to_stacks 00GZ "a unique factorization domain is integrally closed in its field of fractions"
  UniqueFactorizationMonoid.instIsIntegrallyClosed

end

@[expose] public section

/-- **Stacks Tag 034L.** If `S` is a normal domain, then the integral closure of
`R` in `S` is a normal domain. -/
@[stacks 034L,
  ega "II 6.3.7" "special case",
  ega "II 6.3.8" "special case",
  ega "II 6.3.9" "special case",
  ega "IV 14.5.5" "partial"]
theorem integralClosure_isNormalDomain
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (hS : IsNormalDomain S) :
    IsNormalDomain (integralClosure R S) := by
  have := hS.isDomain
  refine ⟨inferInstance, ?_⟩
  set Rbar := integralClosure R S
  have hinj : Function.Injective (algebraMap Rbar (FractionRing S)) := by
    rw [IsScalarTower.algebraMap_eq Rbar S (FractionRing S)]
    exact (IsFractionRing.injective S (FractionRing S)).comp Subtype.coe_injective
  rw [isIntegrallyClosed_iff (FractionRing Rbar)]
  intro x hx
  let φ : FractionRing Rbar →ₐ[Rbar] FractionRing S :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId Rbar (FractionRing S)) hinj
  have h : IsIntegral R (φ x) :=
    isIntegral_trans (A := Rbar) _ ((isIntegral_algHom_iff φ φ.toRingHom.injective).mpr hx)
  obtain ⟨s, hs⟩ :=
    (isIntegrallyClosed_iff (FractionRing S)).mp hS.isIntegrallyClosed h.tower_top
  have hsmem : s ∈ Rbar :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R S (FractionRing S))
      (IsFractionRing.injective S (FractionRing S))).mp (by simpa [hs] using h)
  exact ⟨⟨s, hsmem⟩, φ.toRingHom.injective ((φ.commutes _).trans hs)⟩

end

@[expose] public section

end

@[expose] public section

/-- Supporting lemma: bijectivity of `Localization.localRingHom` along a surjective ring hom
whose kernel is killed in the localization at `I`. -/
private theorem isNormalRing_pi.localRingHom_bijective
    {S P : Type*} [CommRing S] [CommRing P] (f : S →+* P)
    (hf : Function.Surjective f) (J : Ideal P) [J.IsPrime] (I : Ideal S) [I.IsPrime]
    (hcomap : I = Ideal.comap f J)
    (hker : ∀ k, f k = 0 → ∃ w ∉ I, w * k = 0) :
    Function.Bijective (Localization.localRingHom I J f hcomap) := by
  have hpre : ∀ s, f s ∈ J.primeCompl → s ∈ I.primeCompl := fun s hs hc =>
    hs (by simpa [hcomap] using hc)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective I.primeCompl z
    rw [Localization.localRingHom_mk'] at hz
    rw [IsLocalization.mk'_eq_zero_iff] at hz ⊢
    obtain ⟨⟨m, hm⟩, hmeq⟩ := hz
    obtain ⟨s, rfl⟩ := hf m
    obtain ⟨w, hw, hweq⟩ := hker (s * a) (by simpa using hmeq)
    exact ⟨⟨w * s, I.primeCompl.mul_mem hw (hpre s hm)⟩, (mul_assoc w s a).trans hweq⟩
  · intro z
    obtain ⟨⟨b, t'⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl z
    obtain ⟨a, rfl⟩ := hf b
    obtain ⟨t, ht⟩ := hf t'.val
    refine ⟨IsLocalization.mk' (Localization.AtPrime I) a ⟨t, hpre t (ht ▸ t'.property)⟩, ?_⟩
    simp [ht]

/-- Supporting lemma: a localization of the product at a prime is ring-isomorphic to a
localization of one of the factors at a prime. -/
private theorem isNormalRing_pi.exists_factor_localization
    {ι : Type*} [Finite ι] (R : ι → Type*) [∀ i, CommRing (R i)]
    (p : Ideal (∀ i, R i)) [p.IsPrime] :
    ∃ (i₀ : ι) (q : Ideal (R i₀)) (_ : q.IsPrime),
      Nonempty (Localization.AtPrime p ≃+* Localization.AtPrime q) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hsum : (1 : ∀ i, R i) = ∑ i, Pi.single i 1 := by
    ext j
    simp [Finset.sum_apply]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, Pi.single i₀ (1 : R i₀) ∉ p := by
    by_contra! hcon
    exact ‹p.IsPrime›.ne_top
      ((Ideal.eq_top_iff_one _).2 (hsum ▸ Ideal.sum_mem _ fun i _ => hcon i))
  set f : (∀ i, R i) →+* R i₀ := Pi.evalRingHom R i₀ with hf_def
  have hfsurj : Function.Surjective f := Function.surjective_eval i₀
  have hker : ∀ k, f k = 0 → ∃ w ∉ p, w * k = 0 := by
    intro k hk
    refine ⟨Pi.single i₀ (1 : R i₀), hi₀, ?_⟩
    ext j
    by_cases hj : j = i₀
    · subst hj
      simpa [hf_def] using hk
    · simp [hj]
  have hkerle : RingHom.ker f ≤ p := fun x hx => by
    obtain ⟨w, hw, h0⟩ := hker x (RingHom.mem_ker.mp hx)
    exact (‹p.IsPrime›.mem_or_mem (h0 ▸ p.zero_mem : w * x ∈ p)).resolve_left hw
  have hJprime : (Ideal.map f p).IsPrime := Ideal.map_isPrime_of_surjective hfsurj hkerle
  have hcomap : p = Ideal.comap f (Ideal.map f p) := by
    rw [Ideal.comap_map_of_surjective f hfsurj, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr hkerle]
  exact ⟨i₀, _, hJprime, ⟨RingEquiv.ofBijective _
    (isNormalRing_pi.localRingHom_bijective f hfsurj _ p hcomap hker)⟩⟩

/-- A finite product of normal rings is normal.
(Stacks Lemma 10.37.16, tag `0CYA`.) -/
@[stacks 0CYA]
theorem isNormalRing_pi
    {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, CommRing (R i)]
    (h : ∀ i, IsNormalRing (R i)) :
    IsNormalRing (∀ i, R i) := by
  refine isNormalRing_iff.2 fun p hp => ?_
  obtain ⟨i₀, q, hq, ⟨e⟩⟩ := isNormalRing_pi.exists_factor_localization R p
  obtain ⟨_, _⟩ := isNormalRing_iff.1 (h i₀) q
  have hdom : IsDomain (Localization.AtPrime p) := e.injective.isDomain e.toRingHom
  exact ⟨hdom, IsIntegrallyClosed.of_equiv e.symm⟩

end
