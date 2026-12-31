/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GRing/Criteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Regular
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParameters
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.MoreOnAlgebra.AdicLifting
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Derivation.Regularity
public import Preliminaries.MoreOnAlgebra.FlatQuotient
public import Preliminaries.MoreOnAlgebra.FormalFibres.QuasiFinite
public import Preliminaries.MoreOnAlgebra.FormalFibres.QuotientCompletion
public import Preliminaries.MoreOnAlgebra.GRing.Defs
public import Preliminaries.MoreOnAlgebra.RegularLocal
import Preliminaries.MoreOnAlgebra.PBasisDifferentials

/-!
# Criteria for a Noetherian ring to be a G-ring

Criteria for a Noetherian ring to be a G-ring, the ascent of geometric regularity of formal fibres
along quasi-finite ring maps, and the theorem that a complete Noetherian local ring is a G-ring.

## Main definitions

* `geometricallyRegularProperty`: geometric regularity as a property of ring maps.

## Main results

* `isGRing_iff_quotientCompletion_isGeometricallyRegular`: a Noetherian ring is a G-ring if and
  only if, for primes `q ≤ p`, the completion of `(R / q)ₚ` tensored with the residue field at
  `q` is geometrically regular.
* `quasiFinite_preserves_geometricallyRegular_formalFibers_and_isGRing`: geometric regularity
  of formal fibres ascends along a finite-type ring map at a prime where it is quasi-finite, and
  G-rings are preserved by quasi-finite ring maps.
* `isGeometricallyRegular_formalFiber_mvPolynomial_mvPowerSeries`: for a polynomial ring `A` in
  finitely many variables over a power-series ring in finitely many variables over a field of
  prime characteristic, the generic formal fibre of `A` at every prime is geometrically regular
  over the fraction field of `A`.
* `isGRing_of_isPrecomplete_maximalIdeal`: a Noetherian local ring complete for its
  maximal-ideal-adic topology is a G-ring.

## References

* [Stacks Project, Tag 07PN](https://stacks.math.columbia.edu/tag/07PN)
* [Stacks Project, Tag 07PP](https://stacks.math.columbia.edu/tag/07PP)
* [Stacks Project, Tag 07PQ](https://stacks.math.columbia.edu/tag/07PQ)
* [Stacks Project, Tag 07PR](https://stacks.math.columbia.edu/tag/07PR)
* [Stacks Project, Tag 07PS](https://stacks.math.columbia.edu/tag/07PS)
-/

@[expose] public section

open DCAG.DerivationExtension

/-! ### A quotient-completion criterion -/

section

open scoped TensorProduct

universe u v w

/-- Geometric regularity as a property of ring maps whose source and target lie in the same
universe. -/
abbrev geometricallyRegularProperty : RingMapProperty.{u, u} :=
  RingMapProperty.geometricallyRegular

/-- A ring map from a field has the property if it is geometrically regular. -/
private lemma geometricallyRegularProperty_iff
    {k A : Type u} [Field k] [CommRing A] (f : k →+* A) :
    geometricallyRegularProperty f ↔
      @Algebra.IsGeometricallyRegular k A _ _ f.toAlgebra :=
  RingMapProperty.geometricallyRegular_iff f

/-- A geometrically regular algebra over a field is a regular ring. -/
lemma isRegularRing_of_isGeometricallyRegular
    {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (h : Algebra.IsGeometricallyRegular k A) : IsRegularRing A :=
  IsRegularRing.of_ringEquiv (Algebra.TensorProduct.lid k A).toRingEquiv

/-- Geometric regularity of `A ⊗[R] k` over `k`, acting on the right factor, is geometric regularity
of `k ⊗[R] A`. -/
private lemma geometricallyRegular_includeRight_iff
    {R k A : Type*} [CommRing R] [Field k] [CommRing A] [Algebra R k] [Algebra R A] :
    (letI : Algebra k (A ⊗[R] k) :=
      (Algebra.TensorProduct.includeRight (R := R)).toRingHom.toAlgebra
     Algebra.IsGeometricallyRegular k (A ⊗[R] k)) ↔
      Algebra.IsGeometricallyRegular k (k ⊗[R] A) := by
  let : Algebra k (A ⊗[R] k) :=
    (Algebra.TensorProduct.includeRight (R := R)).toRingHom.toAlgebra
  let e : A ⊗[R] k ≃ₐ[k] k ⊗[R] A :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R A k).toRingEquiv)
      (fun _ ↦ rfl)
  exact ⟨fun h ↦ @Algebra.IsGeometricallyRegular.of_algEquiv _ _ _ _ _ _ _ _ h e,
    fun h ↦ @Algebra.IsGeometricallyRegular.of_algEquiv _ _ _ _ _ _ _ _ h e.symm⟩

/-- A G-ring is a Noetherian ring whose local rings have geometrically regular formal fibres. -/
private lemma isGRing_iff_forall_isGeometricallyRegular_formalFiber {R : Type u} [CommRing R] :
    IsGRing R ↔ IsNoetherianRing R ∧ ∀ (p : PrimeSpectrum R)
      (q : PrimeSpectrum (Localization.AtPrime p.asIdeal)),
      letI := (Algebra.TensorProduct.includeRight (R := Localization.AtPrime p.asIdeal)
        (A := AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal))
          (Localization.AtPrime p.asIdeal)) (B := q.asIdeal.ResidueField)).toRingHom.toAlgebra
      Algebra.IsGeometricallyRegular q.asIdeal.ResidueField
        (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal))
          (Localization.AtPrime p.asIdeal) ⊗[Localization.AtPrime p.asIdeal]
            q.asIdeal.ResidueField) := by
  simp only [geometricallyRegular_includeRight_iff]
  constructor
  · rintro ⟨hN, h⟩
    exact ⟨hN, fun p q ↦ ((RingHom.isRegular_algebraMap_iff.mp (h p.asIdeal)).2 q.asIdeal).2⟩
  · rintro ⟨hN, h⟩
    refine ⟨hN, fun p hp ↦ RingHom.isRegular_algebraMap_iff.mpr
      ⟨RingHom.flat_algebraMap_iff.mpr inferInstance, fun q hq ↦ ?_⟩⟩
    exact ⟨(h ⟨p, hp⟩ ⟨q, hq⟩).isNoetherianRing, h ⟨p, hp⟩ ⟨q, hq⟩⟩

/-- The G-rings are the `P`-rings for geometric regularity `P`. -/
private lemma isGRing_iff_isPRing_geometricallyRegular {R : Type u} [CommRing R] :
    IsGRing R ↔ IsPRing geometricallyRegularProperty R := by
  simp only [isGRing_iff_forall_isGeometricallyRegular_formalFiber, isPRing_iff,
    formalFibersHave_iff, geometricallyRegularProperty_iff]

/-- A Noetherian ring is a G-ring if and only if every completed localization of a prime
quotient, after base change to the residue field of the smaller prime, is geometrically regular. -/
@[stacks 07PN]
theorem isGRing_iff_quotientCompletion_isGeometricallyRegular
    {R : Type u} [CommRing R] [IsNoetherianRing R] :
    IsGRing R ↔
      ∀ (p q : PrimeSpectrum R) (_hqp : q.asIdeal ≤ p.asIdeal),
        let Q := R ⧸ q.asIdeal
        let S := Localization
          (Submonoid.map (Ideal.Quotient.mk q.asIdeal) p.asIdeal.primeCompl)
        @Algebra.IsGeometricallyRegular q.asIdeal.ResidueField
          (AdicCompletion
              ((p.asIdeal.map (Ideal.Quotient.mk q.asIdeal)).map (algebraMap Q S)) S ⊗[Q]
            q.asIdeal.ResidueField)
          inferInstance inferInstance Algebra.TensorProduct.rightAlgebra := by
  rw [isGRing_iff_isPRing_geometricallyRegular, propertyRing_iff_quotientCompletion_fibers]
  exact ⟨fun h p q hp ↦ (geometricallyRegularProperty_iff _).mp (h p q hp),
    fun h p q hp ↦ (geometricallyRegularProperty_iff _).mpr (h p q hp)⟩

end

/-! ### Quasi-finite ring maps -/

section

open IsLocalRing
open scoped TensorProduct

universe u v w x

/-- The local ring of `T` at a prime `p` is regular if some localization of `T` at a submonoid
disjoint from `p` is a regular ring. -/
private lemma isRegularLocalRing_atPrime_of_isRegularRing_localization
    {T : Type*} [CommRing T] (M : Submonoid T) (L : Type*) [CommRing L] [Algebra T L]
    [IsLocalization M L] [IsRegularRing L] (p : Ideal T) [p.IsPrime] (hM : M ≤ p.primeCompl) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  let := IsLocalization.localizationAlgebraOfSubmonoidLe L (Localization.AtPrime p)
    M p.primeCompl hM
  have := IsLocalization.localization_isScalarTower_of_submonoid_le L (Localization.AtPrime p)
    M p.primeCompl hM
  have := IsLocalization.isLocalization_of_submonoid_le L (Localization.AtPrime p) M p.primeCompl hM
  have : IsRegularRing (Localization.AtPrime p) :=
    isRegularRing_of_isLocalization (p.primeCompl.map (algebraMap T L))
  exact .of_isRegularRing_of_isLocalRing _

/-- Geometric regularity of a Noetherian algebra can be checked on its local rings. -/
private lemma geometricallyRegular_localization_iff
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A] :
    (∀ q : PrimeSpectrum A, Algebra.IsGeometricallyRegular k
      (Localization.AtPrime q.asIdeal)) ↔ Algebra.IsGeometricallyRegular k A := by
  refine ⟨fun h ↦ ⟨fun K _ _ _ ↦ ?_⟩, fun _ q ↦ .of_isLocalization q.asIdeal.primeCompl⟩
  have := DCAG.FormalFibres.isNoetherianRing_tensorProduct_right k K A
  refine isRegularRing_iff.mpr fun p hp ↦ ?_
  let q : PrimeSpectrum A :=
    ⟨p.comap (Algebra.TensorProduct.includeRight (R := k)).toRingHom, inferInstance⟩
  let M := q.asIdeal.primeCompl.map (Algebra.TensorProduct.includeRight (R := k) (A := K))
  have := (h q).isRegularRing_tensorProduct K
  have : IsRegularRing (Localization M) := .of_ringEquiv
    (IsLocalization.tensorProductEquivOfMapIncludeRight k K q.asIdeal.primeCompl
      (Localization.AtPrime q.asIdeal) (Localization M)).toRingEquiv
  refine isRegularLocalRing_atPrime_of_isRegularRing_localization M (Localization M) p ?_
  rintro _ ⟨a, ha, rfl⟩
  exact ha

/-- The property holds for a structure map if the algebra is geometrically regular. -/
private lemma geometricallyRegularProperty_algebraMap_iff
    {k A : Type*} [Field k] [CommRing A] [Algebra k A] :
    RingMapProperty.geometricallyRegular (algebraMap k A) ↔
      Algebra.IsGeometricallyRegular k A := by
  rw [RingMapProperty.geometricallyRegular_iff, toAlgebra_algebraMap]

/-- The G-rings are the `P`-rings for geometric regularity `P`, in any universes. -/
private lemma isPRingAt_geometricallyRegular_iff_isGRing (R : Type u) [CommRing R] :
    IsPRingAt.{u, w, x} RingMapProperty.geometricallyRegular R ↔ IsGRing R := by
  simp only [isGRing_iff_forall_isGeometricallyRegular_formalFiber, IsPRingAt, FormalFibersHaveAt,
    RingMapProperty.geometricallyRegular_holds_iff]

/-- Let `R → S` be a finite-type map of Noetherian rings and let `q' ⊆ p'` be primes of
`S` at which the map is quasi-finite at `p'`. Geometric regularity ascends from the corresponding
formal fibre over `R` to that over `S`; it therefore ascends for every formal fibre of the local
rings at the two primes. If the map is quasi-finite everywhere, it also carries the G-ring
property from `R` to `S`. -/
@[stacks 07PP]
theorem quasiFinite_preserves_geometricallyRegular_formalFibers_and_isGRing
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsNoetherianRing S] [Algebra.FiniteType R S]
    (q' p' : Ideal S) [q'.IsPrime] [p'.IsPrime] (hq'p' : q' ≤ p')
    [Algebra.QuasiFiniteAt R p'] :
    ((let T := AdicCompletion (maximalIdeal (Localization.AtPrime (Ideal.under R p')))
          (Localization.AtPrime (Ideal.under R p')) ⊗[R] (Ideal.under R q').ResidueField
      letI : Algebra (Ideal.under R q').ResidueField T :=
        (Algebra.TensorProduct.includeRight (R := R)).toRingHom.toAlgebra
      Algebra.IsGeometricallyRegular (Ideal.under R q').ResidueField T) →
      (let T := AdicCompletion (maximalIdeal (Localization.AtPrime p'))
          (Localization.AtPrime p') ⊗[S] q'.ResidueField
      letI : Algebra q'.ResidueField T :=
        (Algebra.TensorProduct.includeRight (R := S)).toRingHom.toAlgebra
      Algebra.IsGeometricallyRegular q'.ResidueField T)) ∧
    ((∀ q : PrimeSpectrum (Localization.AtPrime (Ideal.under R p')),
        let T := AdicCompletion (maximalIdeal (Localization.AtPrime (Ideal.under R p')))
            (Localization.AtPrime (Ideal.under R p')) ⊗[Localization.AtPrime (Ideal.under R p')]
          q.asIdeal.ResidueField
        letI : Algebra q.asIdeal.ResidueField T :=
          (Algebra.TensorProduct.includeRight : q.asIdeal.ResidueField →ₐ[
            Localization.AtPrime (Ideal.under R p')] T).toRingHom.toAlgebra
        Algebra.IsGeometricallyRegular q.asIdeal.ResidueField T) →
      ∀ q : PrimeSpectrum (Localization.AtPrime p'),
        let T := AdicCompletion (maximalIdeal (Localization.AtPrime p'))
            (Localization.AtPrime p') ⊗[Localization.AtPrime p'] q.asIdeal.ResidueField
        letI : Algebra q.asIdeal.ResidueField T :=
          (Algebra.TensorProduct.includeRight :
            q.asIdeal.ResidueField →ₐ[Localization.AtPrime p'] T).toRingHom.toAlgebra
        Algebra.IsGeometricallyRegular q.asIdeal.ResidueField T) ∧
    (Algebra.QuasiFinite R S → IsGRing R → IsGRing S) := by
  have h := quasiFinite_preserves_formalFiberProperty.{u, v, 0, 0}
    RingMapProperty.geometricallyRegular
    (by
      intro k K A _ _ _ _ _ _ _ _ hg
      apply (RingMapProperty.geometricallyRegular_iff _).mpr
      apply geometricallyRegular_includeRight_iff.mpr
      let : Algebra.IsGeometricallyRegular k A :=
        geometricallyRegularProperty_algebraMap_iff.mp hg
      exact DCAG.GeometricallyRegular.SeparableBase.isGeometricallyRegular_tensorProduct k K A)
    (by
      intro k A _ _ _ _
      simp only [geometricallyRegularProperty_algebraMap_iff]
      exact geometricallyRegular_localization_iff k A)
    (R := R) q' p' hq'p'
  refine ⟨?_, ?_, ?_⟩
  · simpa only [RingMapProperty.geometricallyRegular_holds_iff] using h.1
  · simpa only [FormalFibersHaveAt,
      RingMapProperty.geometricallyRegular_holds_iff] using h.2.1
  · exact fun hQ hR ↦ (isPRingAt_geometricallyRegular_iff_isGRing.{v, u, 0} S).mp <|
      h.2.2 hQ ((isPRingAt_geometricallyRegular_iff_isGRing.{u, v, 0} R).mpr hR)

end

/-! ### Formal fibres of polynomial rings over power-series rings -/

section

open IsLocalRing
open scoped TensorProduct Pointwise

universe u v w

attribute [local instance 2000] Ring.toIntAlgebra

/-- A derivation of `B` extends to the generic formal fibre at `q`. -/
private theorem exists_derivation_formalFiber_extends
    {B : Type*} [CommRing B] (q : Ideal B) [q.IsPrime]
    (M : Type*) [Field M] [Algebra B M] [IsFractionRing B M]
    (D : Derivation ℤ B B) :
    ∃ E : Derivation ℤ
        (AdicCompletion (maximalIdeal (Localization.AtPrime q))
          (Localization.AtPrime q) ⊗[B] M)
        (AdicCompletion (maximalIdeal (Localization.AtPrime q))
          (Localization.AtPrime q) ⊗[B] M),
      DCAG.DerivationExtension.ExtendsAlong
        (algebraMap B (AdicCompletion (maximalIdeal (Localization.AtPrime q))
          (Localization.AtPrime q) ⊗[B] M)) D E := by
  let Q := Localization.AtPrime q
  let C := AdicCompletion (maximalIdeal Q) Q
  let T := C ⊗[B] M
  let Dq : Derivation ℤ Q Q := DCAG.DerivationExtension.locDeriv D q.primeCompl Q
  have hDq : DCAG.DerivationExtension.ExtendsAlong (algebraMap B Q) D Dq :=
    DCAG.DerivationExtension.locDeriv_extendsAlong D q.primeCompl Q
  obtain ⟨Dc, hDc⟩ :=
    DCAG.DerivationExtension.exists_derivation_adicCompletion Q Dq (maximalIdeal Q)
  let E : Derivation ℤ T T :=
    DCAG.DerivationExtension.locDeriv Dc (Algebra.algebraMapSubmonoid C (nonZeroDivisors B)) T
  have hE : DCAG.DerivationExtension.ExtendsAlong (algebraMap C T) Dc E :=
    DCAG.DerivationExtension.locDeriv_extendsAlong Dc (Algebra.algebraMapSubmonoid C
      (nonZeroDivisors B)) T
  refine ⟨E, fun b ↦ ?_⟩
  rw [IsScalarTower.algebraMap_apply B C T, hE,
    IsScalarTower.algebraMap_apply B Q C, hDc, hDq,
    ← IsScalarTower.algebraMap_apply B Q C]
  exact (IsScalarTower.algebraMap_apply B C T (D b)).symm

/-- If `D f ≠ 0` for a derivation `D` of `B`, then some derivation of the generic formal fibre at
`q` maps `f` to a unit. -/
private theorem exists_derivation_formalFiber_isUnit
    {B : Type*} [CommRing B] [IsDomain B] (q : Ideal B) [q.IsPrime]
    (M : Type*) [Field M] [Algebra B M] [IsFractionRing B M]
    (D : Derivation ℤ B B) (f : B) (hf : D f ≠ 0) :
    ∃ E : Derivation ℤ
        (AdicCompletion (maximalIdeal (Localization.AtPrime q))
          (Localization.AtPrime q) ⊗[B] M)
        (AdicCompletion (maximalIdeal (Localization.AtPrime q))
          (Localization.AtPrime q) ⊗[B] M),
      IsUnit (E (algebraMap B _ f)) := by
  obtain ⟨E, hE⟩ := exists_derivation_formalFiber_extends q M D
  refine ⟨E, ?_⟩
  rw [hE]
  let C := AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)
  have hne : algebraMap B M (D f) ≠ 0 :=
    by simpa only [map_zero] using (IsFractionRing.injective B M).ne hf
  have hu := (isUnit_iff_ne_zero.mpr hne).map
    (Algebra.TensorProduct.includeRight : M →ₐ[B] C ⊗[B] M)
  rwa [AlgHom.commutes] at hu

/-- A power series ring in finitely many variables over a field is complete. -/
private theorem isAdicComplete_maximalIdeal_mvPowerSeries
    (k : Type*) [Field k] (n : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) k)) (MvPowerSeries (Fin n) k) := by
  rw [MvPowerSeries.maximalIdeal_eq_span_range_X]
  infer_instance

/-- A regular local ring is a regular ring. -/
private theorem isRegularRing_of_isRegularLocalRing (R : Type*) [CommRing R]
    [IsRegularLocalRing R] : IsRegularRing R :=
  ((IsLocalRing.isRegularRing_tfae (R := R)).out 1 3).mp (inferInstance : IsRegularLocalRing R)

/-- The generic formal fibres of a regular ring are regular. -/
private theorem isRegularRing_formalFiber
    {A : Type*} [CommRing A] [IsRegularRing A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (q : Ideal A) [q.IsPrime] :
    IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q) ⊗[A] K) := by
  let Q := Localization.AtPrime q
  let C := AdicCompletion (maximalIdeal Q) Q
  have : IsRegularLocalRing C :=
    isRegularLocalRing_iff_adicCompletion_maximalIdeal.mp inferInstance
  have : IsRegularRing C := isRegularRing_of_isRegularLocalRing C
  exact isRegularRing_of_isLocalization
    (Algebra.algebraMapSubmonoid C (nonZeroDivisors A))

/-- If every element of `B` has a power in `A`, then at most one prime of `B` lies over `q`. -/
private theorem subsingleton_primesOver_of_pow_mem
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (hpow : ∀ b : B, ∃ n : ℕ, 0 < n ∧ b ^ n ∈ (algebraMap A B).range)
    (q : Ideal A) : Subsingleton (q.primesOver B) := by
  refine ⟨fun r s ↦ Subtype.ext (Ideal.ext fun b ↦ ?_)⟩
  obtain ⟨n, hn, a, ha⟩ := hpow b
  have hcomap : r.1.comap (algebraMap A B) = s.1.comap (algebraMap A B) :=
    (Ideal.LiesOver.over (P := r.1) (p := q)).symm.trans
      (Ideal.LiesOver.over (P := s.1) (p := q))
  rw [← (Ideal.primesOver.isPrime q r).pow_mem_iff_mem n hn,
    ← (Ideal.primesOver.isPrime q s).pow_mem_iff_mem n hn, ← ha]
  exact SetLike.ext_iff.mp hcomap a

/-- Let `A` be a normal domain with fraction field `K`, and `B` an integral extension in a purely
inseparable extension of `K`. Every element of `B` has a `p ^ n`-th power in `A`. -/
private theorem pow_mem_range_of_isIntegral_of_isPurelyInseparable
    {A B K L : Type*} [CommRing A] [CommRing B] [IsIntegrallyClosed A]
    [Field K] [Field L] [Algebra A B] [Algebra.IsIntegral A B]
    [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L]
    [Algebra B L] [IsScalarTower A B L] [IsScalarTower A K L]
    [FaithfulSMul B L] [IsPurelyInseparable K L]
    (p : ℕ) [Fact p.Prime] [CharP K p] (b : B) :
    ∃ n : ℕ, b ^ p ^ n ∈ (algebraMap A B).range := by
  obtain ⟨n, x, hx⟩ := IsPurelyInseparable.pow_mem K p (algebraMap B L b)
  have hxint : IsIntegral A x := by
    apply (isIntegral_algebraMap_iff (B := L)).mp
    rw [hx]
    exact ((Algebra.IsIntegral.isIntegral b).algebraMap (B := L)).pow _
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxint
  refine ⟨n, a, ?_⟩
  apply FaithfulSMul.algebraMap_injective B L
  rw [← IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A K L,
    ha, hx, map_pow]

/-- Let `A` be a normal domain with fraction field `K`, and `B` a finite extension in a purely
inseparable extension of `K`. At most one prime of `B` lies over `q`. -/
private theorem subsingleton_primesOver_of_isPurelyInseparable
    {A B K M : Type*} [CommRing A] [IsIntegrallyClosed A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field M] [Algebra A M] [Algebra B M] [Algebra K M]
    [IsScalarTower A B M] [IsScalarTower A K M] [FaithfulSMul B M]
    [IsPurelyInseparable K M] (p : ℕ) [Fact p.Prime] [CharP K p] (q : Ideal A) :
    Subsingleton (q.primesOver B) :=
  subsingleton_primesOver_of_pow_mem
    (fun b ↦ by
      obtain ⟨n, hn⟩ := pow_mem_range_of_isIntegral_of_isPurelyInseparable
        (A := A) (B := B) (K := K) (L := M) p b
      exact ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos n, hn⟩) q

/-- Let `B` be finite over `A`. If `r` is the only prime of `B` over `q`, then `A_q^ ⊗[A] M` is
`B_r^ ⊗[B] M` for every `B`-algebra `M`. -/
private theorem nonempty_ringEquiv_formalFiber_of_subsingleton_primesOver
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [Module.Finite A B]
    (q : Ideal A) [q.IsPrime] [Subsingleton (q.primesOver B)] (r : q.primesOver B)
    (M : Type*) [CommRing M] [Algebra A M] [Algebra B M] [IsScalarTower A B M] :
    Nonempty
      ((AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) ⊗[A] M)
        ≃+* (AdicCompletion (maximalIdeal (Localization.AtPrime r.1))
          (Localization.AtPrime r.1) ⊗[B] M)) := by
  classical
  let C := AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)
  let F := fun s : q.primesOver B ↦
    AdicCompletion (maximalIdeal (Localization.AtPrime s.1)) (Localization.AtPrime s.1)
  obtain ⟨e⟩ := AdicCompletion.nonempty_algEquiv_pi_primesOver (S := B)
    q (Localization.AtPrime q) (fun s ↦ Localization.AtPrime s.1)
  have heval : Function.Bijective (Pi.evalAlgHom B F r) := by
    refine ⟨fun x y h ↦ funext fun s ↦ ?_, fun x ↦ ⟨Pi.single r x, by simp⟩⟩
    obtain rfl : s = r := Subsingleton.elim _ _
    exact h
  let e' : B ⊗[A] C ≃ₐ[B] F r := e.trans (AlgEquiv.ofBijective _ heval)
  let eM := Algebra.TensorProduct.congr (AlgEquiv.refl : M ≃ₐ[B] M) e'
  exact ⟨(Algebra.TensorProduct.comm A C M).toRingEquiv.trans
    ((Algebra.TensorProduct.cancelBaseChange A B B M C).symm.toRingEquiv.trans
      (eM.toRingEquiv.trans (Algebra.TensorProduct.comm B M (F r)).toRingEquiv))⟩

/-- The base change of `R[X] / (P)` to `T` is `T[X] / (P)`. -/
private theorem nonempty_algEquiv_tensor_adjoinRoot
    {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] (P : Polynomial R) :
    Nonempty (T ⊗[R] AdjoinRoot P ≃ₐ[T] AdjoinRoot (P.map (algebraMap R T))) :=
  ⟨(AdjoinRoot.tensorAlgEquiv P
    (P.map (Algebra.TensorProduct.includeRight : R →ₐ[R] T ⊗[R] R)) rfl).trans
      (AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid R T T) _ _ (by
        apply Associated.of_eq
        rw [Polynomial.map_map]
        congr 1
        ext r
        simp [Algebra.smul_def]))⟩

/-- Let `T` be a regular `R`-algebra with a derivation that maps `f` to a unit. Then `T[X] / (X ^ n
- f)` is regular. -/
private theorem isRegularRing_tensor_adjoinRoot_of_isUnit_derivation
    {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] [IsRegularRing T]
    (f : R) (D : Derivation ℤ T T) (hD : IsUnit (D (algebraMap R T f))) (n : ℕ) :
    IsRegularRing (T ⊗[R] AdjoinRoot (Polynomial.X ^ n - Polynomial.C f)) := by
  have hreg := isRegularRing_quotient_polynomial_sub_C_of_isUnit_derivation
    (algebraMap R T f) D hD ((Polynomial.X : Polynomial ℤ) ^ n)
  have : IsRegularRing (AdjoinRoot
      ((Polynomial.X ^ n - Polynomial.C f).map (algebraMap R T))) := by
    change IsRegularRing (Polynomial T ⧸ Ideal.span
      {(Polynomial.X ^ n - Polynomial.C f).map (algebraMap R T)})
    have hP : (Polynomial.X ^ n - Polynomial.C f).map (algebraMap R T) =
        (Polynomial.X : Polynomial T) ^ n - Polynomial.C (algebraMap R T f) := by simp
    have hZ : ((Polynomial.X : Polynomial ℤ) ^ n).map (algebraMap ℤ T) =
        (Polynomial.X : Polynomial T) ^ n := by simp
    rw [hP]
    rwa [hZ] at hreg
  obtain ⟨e⟩ := nonempty_algEquiv_tensor_adjoinRoot (T := T) (Polynomial.X ^ n - Polynomial.C f)
  exact IsRegularRing.of_ringEquiv e.symm.toRingEquiv

/-- Derivations are transported along ring isomorphisms. -/
private theorem exists_derivation_ringEquiv_extends
    {R S : Type*} [CommRing R] [CommRing S] (D : Derivation ℤ R R) (e : R ≃+* S) :
    ∃ E : Derivation ℤ S S, DCAG.DerivationExtension.ExtendsAlong e.toRingHom D E := by
  let E := e.toIntAlgEquiv
  let F := E.toLinearMap.comp (D.toLinearMap.comp E.symm.toLinearMap)
  have hF : ∀ x y, F (x * y) = x • F y + y • F x := by
    intro x y
    change e (D (e.symm (x * y))) = x * e (D (e.symm y)) + y * e (D (e.symm x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, e.apply_symm_apply]
  refine ⟨Derivation.mk' F hF, fun x ↦ ?_⟩
  change e (D (e.symm (e x))) = e (D x)
  rw [e.symm_apply_apply]

/-- Let `B` be a domain of finite type over a complete Noetherian local ring, of characteristic `p`,
with fraction field `M`, and let `f ∈ B` be no `p`-th power in `M`. If the generic formal fibre at
`q` is regular, then so is its base change to `M[X] / (X ^ p - f)`. -/
private theorem isRegularRing_formalFiber_adjoinRoot
    {p : ℕ} [Fact p.Prime] {R B M : Type*}
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [CommRing B] [IsDomain B] [CharP B p] [Algebra R B] [Algebra.FiniteType R B]
    [Field M] [Algebra B M] [IsFractionRing B M]
    (q : Ideal B) [q.IsPrime] (f : B)
    (hf : ¬ ∃ x : M, algebraMap B M f = x ^ p)
    (hreg : IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q) ⊗[B] M)) :
    IsRegularRing ((M ⊗[B] AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q)) ⊗[M]
        AdjoinRoot (Polynomial.X ^ p - Polynomial.C (algebraMap B M f))) := by
  let C := AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)
  let e := Algebra.TensorProduct.comm B C M
  have : IsRegularRing (C ⊗[B] M) := hreg
  have : IsRegularRing (M ⊗[B] C) := IsRegularRing.of_ringEquiv e.toRingEquiv
  obtain ⟨D, hD⟩ :=
    exists_derivation_apply_ne_zero_of_not_pow_fractionRing (R := R) f hf
  obtain ⟨E, hE⟩ := exists_derivation_formalFiber_isUnit q M D f hD
  obtain ⟨E', hE'⟩ := exists_derivation_ringEquiv_extends E e.toRingEquiv
  apply isRegularRing_tensor_adjoinRoot_of_isUnit_derivation (D := E')
  have he : algebraMap M (M ⊗[B] C) (algebraMap B M f) = e (algebraMap B (C ⊗[B] M) f) := by
    rw [AlgEquiv.commutes]
    exact (IsScalarTower.algebraMap_apply B M (M ⊗[B] C) f).symm
  rw [he, show E' (e (algebraMap B (C ⊗[B] M) f)) =
      e (E (algebraMap B (C ⊗[B] M) f)) from hE' _]
  exact hE.map e.toRingHom

/-- The same for an extension `L` of `M` isomorphic to `M[X] / (X ^ p - f)`. -/
private theorem isRegularRing_formalFiber_of_adjoinRoot_algEquiv
    {p : ℕ} [Fact p.Prime] {R B M L : Type*}
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [CommRing B] [IsDomain B] [CharP B p] [Algebra R B] [Algebra.FiniteType R B]
    [Field M] [Algebra B M] [IsFractionRing B M]
    [CommRing L] [Algebra B L] [Algebra M L] [IsScalarTower B M L]
    (q : Ideal B) [q.IsPrime] (f : B)
    (hf : ¬ ∃ x : M, algebraMap B M f = x ^ p)
    (e : AdjoinRoot (Polynomial.X ^ p - Polynomial.C (algebraMap B M f)) ≃ₐ[M] L)
    (hreg : IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q) ⊗[B] M)) :
    IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q) ⊗[B] L) := by
  let C := AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)
  let T := M ⊗[B] C
  have : IsRegularRing (T ⊗[M]
      AdjoinRoot (Polynomial.X ^ p - Polynomial.C (algebraMap B M f))) :=
    isRegularRing_formalFiber_adjoinRoot (R := R) q f hf hreg
  have : IsRegularRing (T ⊗[M] L) := IsRegularRing.of_ringEquiv
    (R := T ⊗[M] AdjoinRoot (Polynomial.X ^ p - Polynomial.C (algebraMap B M f)))
    (Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[M] T) e).toRingEquiv
  exact IsRegularRing.of_ringEquiv (R := T ⊗[M] L)
    ((Algebra.TensorProduct.comm M T L).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange B M M L C).toRingEquiv.trans
        (Algebra.TensorProduct.comm B L C).toRingEquiv))

/-- The formal fibre `A_q^ ⊗[A] K` is geometrically regular if `A_q^ ⊗[A] L` is regular for all
finite purely inseparable extensions `L` of `K`. -/
private theorem isGeometricallyRegular_formalFiber_of_finite_isPurelyInseparable
    {A : Type*} {K : Type u} [CommRing A] [Field K] [Algebra A K]
    (q : Ideal A) [q.IsPrime]
    (h : ∀ (L : Type u) [Field L] [Algebra K L] [Module.Finite K L]
      [IsPurelyInseparable K L],
      letI : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
      IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime q))
        (Localization.AtPrime q) ⊗[A] L)) :
    let T := AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q) ⊗[A] K
    letI : Algebra K T :=
      (Algebra.TensorProduct.includeRight : K →ₐ[A] T).toRingHom.toAlgebra
    Algebra.IsGeometricallyRegular K T := by
  let C := AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)
  let T := C ⊗[A] K
  let : Algebra K T :=
    (Algebra.TensorProduct.includeRight : K →ₐ[A] T).toRingHom.toAlgebra
  let e : T ≃ₐ[K] K ⊗[A] C :=
    { (Algebra.TensorProduct.comm A C K).toRingEquiv with
      commutes' := fun k ↦ by
        change (Algebra.TensorProduct.comm A C K) (1 ⊗ₜ[A] k) = k ⊗ₜ[A] 1
        exact Algebra.TensorProduct.comm_tmul A 1 k }
  constructor
  apply (Algebra.forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable
    K T).mpr
  intro L _ _ _ _
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsRegularRing (C ⊗[A] L) := h L
  let eL : L ⊗[K] T ≃+* C ⊗[A] L :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[K] L) e).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange A K K L C).toRingEquiv.trans
        (Algebra.TensorProduct.comm A L C).toRingEquiv)
  exact IsRegularRing.of_ringEquiv (R := C ⊗[A] L) eL.symm

/-- An element of the fraction field of `B` which is no `p`-th power becomes an element of `B` with
the same property after multiplication by the `p`-th power of some `d ≠ 0` in `B`. -/
private theorem exists_mul_pow_eq_algebraMap_of_not_pow
    {B M : Type*} [CommRing B] [IsDomain B] [Field M] [Algebra B M] [IsFractionRing B M]
    (p : ℕ) (hp : 0 < p) (f : M) (hf : ¬ ∃ x : M, f = x ^ p) :
    ∃ d b : B, d ≠ 0 ∧ algebraMap B M d ^ p * f = algebraMap B M b ∧
      ¬ ∃ x : M, algebraMap B M b = x ^ p := by
  obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors B) f
  have hd0 : (d : B) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.property
  have hdm : algebraMap B M d ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective B M).ne hd0
  let b := a * (d : B) ^ (p - 1)
  have hb : algebraMap B M d ^ p * f = algebraMap B M b := by
    dsimp [b]
    rw [map_mul, map_pow, ← hd]
    conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
    ring
  refine ⟨d, b, hd0, hb, ?_⟩
  rintro ⟨x, hx⟩
  refine hf ⟨x / algebraMap B M d, ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero _ hdm), mul_comm, hb, hx]

/-- A generator of a simple extension stays one after multiplication by a nonzero scalar. -/
private theorem adjoin_simple_mul_algebraMap_eq_top
    {M N : Type*} [Field M] [Field N] [Algebra M N] {x : N} {d : M} (hd : d ≠ 0)
    (hgen : IntermediateField.adjoin M {x} = ⊤) :
    IntermediateField.adjoin M {x * algebraMap M N d} = ⊤ := by
  refine top_unique (hgen.ge.trans (IntermediateField.adjoin_simple_le_iff.mpr ?_))
  have h := mul_mem (IntermediateField.mem_adjoin_simple_self M (x * algebraMap M N d))
    ((IntermediateField.adjoin M {x * algebraMap M N d}).algebraMap_mem d⁻¹)
  rwa [mul_assoc, ← map_mul, mul_inv_cancel₀ hd, map_one, mul_one] at h

/-- Let `M` be the fraction field of `B`. An extension of `M` generated by a `p`-th root of an
element which is no `p`-th power is generated by such a root of an element of `B`. -/
private theorem exists_adjoin_eq_top_pow_eq_algebraMap
    {B M N : Type*} [CommRing B] [IsDomain B] [Field M] [Algebra B M] [IsFractionRing B M]
    [Field N] [Algebra M N] {p : ℕ} (hp : 0 < p) (x : N) (f : M) (hf : ¬ ∃ y : M, f = y ^ p)
    (hx : x ^ p = algebraMap M N f) (hgen : IntermediateField.adjoin M {x} = ⊤) :
    ∃ (y : N) (b : B), (¬ ∃ z : M, algebraMap B M b = z ^ p) ∧
      y ^ p = algebraMap M N (algebraMap B M b) ∧ IntermediateField.adjoin M {y} = ⊤ := by
  obtain ⟨d, b, hd, hb, hbp⟩ := exists_mul_pow_eq_algebraMap_of_not_pow (B := B) p hp f hf
  refine ⟨x * algebraMap M N (algebraMap B M d), b, hbp, ?_, adjoin_simple_mul_algebraMap_eq_top
    ((map_ne_zero_iff _ (IsFractionRing.injective B M)).mpr hd) hgen⟩
  rw [mul_pow, hx, ← map_pow, ← map_mul, mul_comm, hb]

/-- The extension of `M` generated by a `p`-th root of an element `f` which is no `p`-th power is
`M[X] / (X ^ p - f)`. -/
private theorem nonempty_adjoinRoot_algEquiv_of_primitive_pow
    {M N : Type*} [Field M] [Field N] [Algebra M N]
    {p : ℕ} [Fact p.Prime] (x : N) (f : M)
    (hf : ¬ ∃ y : M, f = y ^ p)
    (hx : x ^ p = algebraMap M N f) (hgen : IntermediateField.adjoin M {x} = ⊤) :
    Nonempty (AdjoinRoot (Polynomial.X ^ p - Polynomial.C f) ≃ₐ[M] N) := by
  have hirr := X_pow_sub_C_irreducible_of_prime (Fact.out : p.Prime)
    (fun y h ↦ hf ⟨y, h.symm⟩)
  have heval : Polynomial.aeval x (Polynomial.X ^ p - Polynomial.C f) = 0 := by
    simp [hx]
  have heq := minpoly.eq_of_irreducible_of_monic hirr heval
    (Polynomial.monic_X_pow_sub_C f (Fact.out : p.Prime).ne_zero)
  have hint : IsIntegral M x := ⟨_, Polynomial.monic_X_pow_sub_C f
    (Fact.out : p.Prime).ne_zero, heval⟩
  rw [heq]
  exact ⟨(IsAdjoinRoot.mkOfPrimitiveElement hint hgen).adjoinRootAlgEquiv⟩

/-- Let `A` be a normal domain of finite type over a complete Noetherian local ring, and `M` a
finite purely inseparable extension of its fraction field. If `A_q^ ⊗[A] M` is regular, then so is
`A_q^ ⊗[A] N` for an extension `N` of `M` generated by a `p`-th root. -/
private theorem isRegularRing_formalFiber_of_primitive_pow
    {R A K M N : Type*} {p : ℕ} [Fact p.Prime]
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Algebra R A] [Algebra.FiniteType R A]
    [Field K] [Algebra A K] [IsFractionRing A K] [CharP K p]
    [Field M] [Algebra A M] [Algebra K M] [IsScalarTower A K M]
    [Module.Finite K M] [IsPurelyInseparable K M]
    [Field N] [Algebra A N] [Algebra M N] [IsScalarTower A M N]
    (q : Ideal A) [q.IsPrime] (x : N) (f : M)
    (hf : ¬ ∃ y : M, f = y ^ p)
    (hx : x ^ p = algebraMap M N f) (hgen : IntermediateField.adjoin M {x} = ⊤)
    (hreg : IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q) ⊗[A] M)) :
    IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q) ⊗[A] N) := by
  obtain ⟨B, _, _⟩ := Algebra.exists_finite_subalgebra_isFractionRing A K M
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType R B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  have : CharP B p := ((algebraMap B M).charP_iff (IsFractionRing.injective B M) p).mpr
    inferInstance
  have hAM : Function.Injective (algebraMap A M) := by
    rw [IsScalarTower.algebraMap_eq A K M]
    exact (algebraMap K M).injective.comp (IsFractionRing.injective A K)
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    fun a b h ↦ hAM (by simpa using congrArg (algebraMap B M) h)
  have := subsingleton_primesOver_of_isPurelyInseparable (B := B) (K := K) (M := M) p q
  obtain ⟨r⟩ := (inferInstance : Nonempty (q.primesOver B))
  obtain ⟨eM⟩ := nonempty_ringEquiv_formalFiber_of_subsingleton_primesOver q r M
  obtain ⟨eN⟩ := nonempty_ringEquiv_formalFiber_of_subsingleton_primesOver q r N
  obtain ⟨y, b, hb, hy, hygen⟩ := exists_adjoin_eq_top_pow_eq_algebraMap (B := B)
    (Fact.out : p.Prime).pos x f hf hx hgen
  obtain ⟨e⟩ := nonempty_adjoinRoot_algEquiv_of_primitive_pow y _ hb hy hygen
  have := isRegularRing_formalFiber_of_adjoinRoot_algEquiv (R := R) r.1 b hb e (.of_ringEquiv eM)
  exact IsRegularRing.of_ringEquiv eN.symm

/-- A proper intermediate field of a purely inseparable extension of exponent characteristic `p`
misses an element whose `p`-th power it contains. -/
private theorem exists_notMem_pow_mem_of_ne_top
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsPurelyInseparable K L]
    (p : ℕ) [Fact p.Prime] [CharP K p] {F : IntermediateField K L} (hF : F ≠ ⊤) :
    ∃ y ∉ F, y ^ p ∈ F := by
  obtain ⟨x, -, hx⟩ := IsConcreteLE.exists_of_lt hF.lt_top
  obtain ⟨m, a, ha⟩ := IsPurelyInseparable.pow_mem F p x
  have hm : x ^ p ^ m ∈ F := ha ▸ a.property
  clear ha
  induction m with
  | zero => exact absurd (by simpa using hm) hx
  | succ m ih =>
    by_cases h : x ^ p ^ m ∈ F
    · exact ih h
    · exact ⟨_, h, by rwa [← pow_mul, ← pow_succ]⟩

/-- Induction along a finite purely inseparable extension of exponent characteristic `p`: a
property of intermediate fields holds for the whole field if it holds for the ground field and is
preserved by adjoining `p`-th roots. -/
private theorem intermediateField_induction_of_pth_root
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Module.Finite K L] [IsPurelyInseparable K L]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (P : IntermediateField K L → Prop) (hbot : P ⊥)
    (hstep : ∀ (F : IntermediateField K L) (x : L), x ∉ F → x ^ p ∈ F →
      P F → P ((IntermediateField.adjoin F {x}).restrictScalars K)) : P ⊤ := by
  have : WellFoundedGT (IntermediateField K L) := StrictMono.wellFoundedGT
    (Subalgebra.toSubmodule.strictMono.comp IntermediateField.toSubalgebra_strictMono)
  obtain ⟨F, hF⟩ := exists_maximal_of_wellFoundedGT P ⟨⊥, hbot⟩
  by_cases htop : F = ⊤
  · exact htop ▸ hF.prop
  obtain ⟨y, hy, hyp⟩ := exists_notMem_pow_mem_of_ne_top p htop
  have hle : F ≤ (IntermediateField.adjoin F {y}).restrictScalars K := fun z hz ↦
    (IntermediateField.adjoin F {y}).algebraMap_mem ⟨z, hz⟩
  exact absurd (hF.le_of_ge (hstep F y hy hyp hF.prop) hle
    (IntermediateField.mem_adjoin_simple_self F y)) hy

/-- Let `A` be a regular normal domain of finite type over a complete Noetherian local ring, with
fraction field `K` of characteristic `p`. Then `A_q^ ⊗[A] L` is regular for every finite purely
inseparable extension `L` of `K`. -/
private theorem isRegularRing_formalFiber_finite_isPurelyInseparable
    {R A K L : Type*} {p : ℕ} [Fact p.Prime]
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [CommRing A] [IsDomain A] [IsRegularRing A] [IsIntegrallyClosed A]
    [Algebra R A] [Algebra.FiniteType R A]
    [Field K] [Algebra A K] [IsFractionRing A K] [CharP K p]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    [Module.Finite K L] [IsPurelyInseparable K L]
    (q : Ideal A) [q.IsPrime] :
    IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q) ⊗[A] L) := by
  let C := AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)
  let P (F : IntermediateField K L) := IsRegularRing (C ⊗[A] F)
  have hbot : P ⊥ := by
    have : IsRegularRing (C ⊗[A] K) := isRegularRing_formalFiber K q
    exact IsRegularRing.of_ringEquiv
      (Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[A] C)
        ((IntermediateField.botEquiv K L).symm.restrictScalars A)).toRingEquiv
  have htop : P ⊤ := intermediateField_induction_of_pth_root K L p P hbot (by
    intro F x hx hxp hF
    have : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let E := IntermediateField.adjoin F {x}
    let : Algebra A E := IntermediateField.algebra' E
    have : IsScalarTower A F E := E.isScalarTower
    let y : E := IntermediateField.AdjoinSimple.gen F x
    let f : F := ⟨x ^ p, hxp⟩
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    have hf : ¬ ∃ z : F, f = z ^ p := by
      rintro ⟨z, hz⟩
      have heq : x = z := frobenius_inj L p (congrArg Subtype.val hz)
      exact hx (heq ▸ z.property)
    have hy : y ^ p = algebraMap F E f := (algebraMap E L).injective rfl
    have hgen : IntermediateField.adjoin F {y} = ⊤ := by
      apply IntermediateField.adjoin_eq_top_of_algebra
      simpa only [IntermediateField.adjoin.powerBasis_gen] using
        (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral x)).adjoin_gen_eq_top
    change IsRegularRing (C ⊗[A] E)
    exact isRegularRing_formalFiber_of_primitive_pow (R := R) (K := K) q y f hf hy hgen hF)
  have : IsRegularRing (C ⊗[A] (⊤ : IntermediateField K L)) := htop
  exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[A] C)
    ((IntermediateField.topEquiv (F := K) (E := L)).restrictScalars A)).toRingEquiv

/-- If `A` is a polynomial ring in `m` variables over the formal power-series
ring in `n` variables over a field `k` of prime characteristic, then the generic formal fibre of
the completion of `A` at any prime ideal is geometrically regular over the fraction field of
`A`. See also [EGA, 0 22.3.4]. -/
@[stacks 07PR]
theorem
    isGeometricallyRegular_formalFiber_mvPolynomial_mvPowerSeries
    {p m n : ℕ} [Fact p.Prime] (k : Type u) (A : Type v) (K : Type w) [Field k] [CharP k p]
    [CommRing A] [Algebra k A]
    (_ : A ≃ₐ[k] MvPolynomial (Fin m) (MvPowerSeries (Fin n) k))
    [Field K] [Algebra A K] [IsFractionRing A K]
    (q : Ideal A) [q.IsPrime] :
    let T := AdicCompletion (maximalIdeal (Localization.AtPrime q))
        (Localization.AtPrime q) ⊗[A] K
    letI : Algebra K T :=
      (Algebra.TensorProduct.includeRight : K →ₐ[A] T).toRingHom.toAlgebra
    Algebra.IsGeometricallyRegular K T := by
  let e := ‹A ≃ₐ[k] MvPolynomial (Fin m) (MvPowerSeries (Fin n) k)›
  let R := MvPowerSeries (Fin n) k
  let S := MvPolynomial (Fin m) R
  have : IsDomain R := NoZeroDivisors.to_isDomain _
  have : IsDomain S := inferInstance
  have : IsDomain A := Function.Injective.isDomain e.toRingEquiv e.injective
  have : IsIntegrallyClosed R :=
    DCAG.FieldTheory.PBasisDifferentials.isIntegrallyClosed_mvPowerSeries k n
  have : IsIntegrallyClosed S :=
    DCAG.FieldTheory.PBasisDifferentials.isIntegrallyClosed_mvPolynomial R m
  have : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  have : IsRegularLocalRing R := MvPowerSeries.isRegularLocalRing k n
  have : IsRegularRing R := isRegularRing_of_isRegularLocalRing R
  have : IsRegularRing A := IsRegularRing.of_ringEquiv e.symm.toRingEquiv
  have : IsAdicComplete (maximalIdeal R) R := isAdicComplete_maximalIdeal_mvPowerSeries k n
  let : Algebra R A := (e.symm.toRingHom.comp (algebraMap R S)).toAlgebra
  let eR : S ≃ₐ[R] A := { e.symm.toRingEquiv with commutes' := fun _ ↦ rfl }
  have : Algebra.FiniteType R A := Algebra.FiniteType.of_surjective eR.toAlgHom eR.surjective
  have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
  have : CharP K p := IsFractionRing.charP_of_isFractionRing A p
  apply isGeometricallyRegular_formalFiber_of_finite_isPurelyInseparable
  intro L _ _ _ _
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact isRegularRing_formalFiber_finite_isPurelyInseparable (R := R) (K := K) (p := p) q

end

/-! ### Complete local rings -/

section

open IsLocalRing
open scoped TensorProduct

universe u v w

namespace DCAG.GRing

/-- A regular ring over a perfect field is geometrically regular. -/
theorem isGeometricallyRegular_of_perfectField (k : Type u) (A : Type v)
    [Field k] [PerfectField k] [CommRing A] [Algebra k A] [IsRegularRing A] :
    Algebra.IsGeometricallyRegular k A := by
  constructor
  apply (Algebra.forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable
    k A).mpr
  intro K _ _ _ _
  let e : k ≃ₐ[k] K := AlgEquiv.ofBijective (Algebra.ofId k K)
    (IsPurelyInseparable.bijective_algebraMap_of_isSeparable k K)
  exact IsRegularRing.of_ringEquiv
    ((Algebra.TensorProduct.lid k A).symm.trans
      (Algebra.TensorProduct.congr e (AlgEquiv.refl : A ≃ₐ[k] A))).toRingEquiv

end DCAG.GRing

/-- The generic formal fibres of a regular ring with perfect fraction field are geometrically
regular. -/
private theorem isGeometricallyRegular_genericFormalFiber_of_perfectField
    (A : Type u) (K : Type v) [CommRing A] [IsRegularRing A]
    [Field K] [PerfectField K] [Algebra A K] [IsFractionRing A K]
    (p : Ideal A) [p.IsPrime] :
    let T := AdicCompletion (maximalIdeal (Localization.AtPrime p))
      (Localization.AtPrime p) ⊗[A] K
    letI : Algebra K T := Algebra.TensorProduct.rightAlgebra
    Algebra.IsGeometricallyRegular K T := by
  let : Algebra K (AdicCompletion (maximalIdeal (Localization.AtPrime p))
      (Localization.AtPrime p) ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
  have := isRegularRing_formalFiber K p
  exact DCAG.GRing.isGeometricallyRegular_of_perfectField K _

/-- A quotient of a complete local ring is complete. -/
private theorem isPrecomplete_maximalIdeal_of_surjective {R : Type u} {S : Type v}
    [CommRing R] [IsLocalRing R] [IsPrecomplete (maximalIdeal R) R]
    [CommRing S] [IsLocalRing S] [Algebra R S]
    (h : Function.Surjective (algebraMap R S)) : IsPrecomplete (maximalIdeal S) S := by
  rw [← IsLocalRing.map_maximalIdeal_of_surjective (algebraMap R S) h,
    IsPrecomplete.map_algebraMap_iff, ← AdicCompletion.of_surjective_iff]
  intro y
  obtain ⟨x, rfl⟩ := AdicCompletion.map_surjective (maximalIdeal R)
    (f := Algebra.linearMap R S) h y
  obtain ⟨r, rfl⟩ := AdicCompletion.of_surjective (I := maximalIdeal R) (M := R) x
  exact ⟨algebraMap R S r,
    (AdicCompletion.map_of (maximalIdeal R) (Algebra.linearMap R S) r).symm⟩

/-- Geometric regularity of `K ⊗[R] C` over `K` depends on the `R`-algebra `K` only up to
isomorphism. -/
private theorem isGeometricallyRegular_tensorProduct_of_algEquiv
    {R : Type u} {K L : Type v} (C : Type w) [CommRing R] [Field K] [Field L]
    [CommRing C] [Algebra R K] [Algebra R L] [Algebra R C]
    (e : K ≃ₐ[R] L) (h : Algebra.IsGeometricallyRegular K (K ⊗[R] C)) :
    Algebra.IsGeometricallyRegular L (L ⊗[R] C) := by
  constructor
  intro E _ _ _
  let : Algebra K L := e.toRingHom.toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
  let : Algebra K E := ((algebraMap L E).comp e.toRingHom).toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra R E := ((algebraMap L E).comp (algebraMap R L)).toAlgebra
  have : IsScalarTower R L E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap L E (algebraMap R L r) = algebraMap L E (e (algebraMap R K r))
    rw [e.commutes]
  have : Algebra.FiniteType K L := Algebra.FiniteType.of_surjective
    (Algebra.ofId K L) e.surjective
  have : Algebra.EssFiniteType K E := Algebra.EssFiniteType.comp K L E
  have := h.isRegularRing_tensorProduct E
  have : IsRegularRing (E ⊗[R] C) := IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange R K K E C).toRingEquiv
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange R L L E C).symm.toRingEquiv

/-- Geometric regularity of a generic formal fibre does not depend on the choice of the fraction
field. -/
private theorem isGeometricallyRegular_genericFormalFiber_of_isFractionRing
    (A : Type u) (K L : Type v) [CommRing A] [Field K] [Field L]
    [Algebra A K] [Algebra A L] [IsFractionRing A K] [IsFractionRing A L]
    (p : Ideal A) [p.IsPrime]
    (h :
      let T := AdicCompletion (maximalIdeal (Localization.AtPrime p))
        (Localization.AtPrime p) ⊗[A] K
      letI : Algebra K T := Algebra.TensorProduct.rightAlgebra
      Algebra.IsGeometricallyRegular K T) :
    let T := AdicCompletion (maximalIdeal (Localization.AtPrime p))
      (Localization.AtPrime p) ⊗[A] L
    letI : Algebra L T := Algebra.TensorProduct.rightAlgebra
    Algebra.IsGeometricallyRegular L T := by
  let C := AdicCompletion (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p)
  let : Algebra K (C ⊗[A] K) := Algebra.TensorProduct.rightAlgebra
  let : Algebra L (C ⊗[A] L) := Algebra.TensorProduct.rightAlgebra
  have := isGeometricallyRegular_tensorProduct_of_algEquiv C
    (IsLocalization.algEquiv (nonZeroDivisors A) K L)
    (.of_algEquiv (Algebra.TensorProduct.commRight A K C).symm)
  exact .of_algEquiv (Algebra.TensorProduct.commRight A L C)

/-- If the generic formal fibres of all complete Noetherian local domains are geometrically regular,
then every complete Noetherian local ring is a G-ring. -/
private theorem isGRing_of_genericFormalFibers_completeLocalDomains
    (h : ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      [IsDomain A] [IsPrecomplete (maximalIdeal A) A] (p : Ideal A) [p.IsPrime],
      let T := AdicCompletion (maximalIdeal (Localization.AtPrime p))
        (Localization.AtPrime p) ⊗[A] (⊥ : Ideal A).ResidueField
      letI : Algebra (⊥ : Ideal A).ResidueField T := Algebra.TensorProduct.rightAlgebra
      Algebra.IsGeometricallyRegular (⊥ : Ideal A).ResidueField T)
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsPrecomplete (maximalIdeal R) R] : IsGRing R := by
  apply isGRing_iff_quotientCompletion_isGeometricallyRegular.mpr
  intro p q hqp
  let Q := R ⧸ q.asIdeal
  let : IsLocalRing Q := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsPrecomplete (maximalIdeal Q) Q :=
    isPrecomplete_maximalIdeal_of_surjective (R := R) Ideal.Quotient.mk_surjective
  let pQ : Ideal Q := p.asIdeal.map (Ideal.Quotient.mk q.asIdeal)
  have : pQ.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hqp
  have hM : Submonoid.map (Ideal.Quotient.mk q.asIdeal) p.asIdeal.primeCompl =
      pQ.primeCompl := by
    simpa only [pQ, Ideal.comap_map_mk hqp] using
      Ideal.map_primeCompl_comap_of_surjective (Ideal.Quotient.mk q.asIdeal)
        Ideal.Quotient.mk_surjective pQ
  dsimp only
  rw [hM, Localization.AtPrime.map_eq_maximalIdeal]
  exact isGeometricallyRegular_genericFormalFiber_of_isFractionRing Q
    (⊥ : Ideal Q).ResidueField q.asIdeal.ResidueField pQ (h Q pQ)

/-- If the generic formal fibres of a domain `A` are geometrically regular, then so are those of a
finite extension `B` of `A`. -/
private theorem isGeometricallyRegular_genericFormalFiber_of_finite
    {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [Module.Finite A B]
    (hinj : Function.Injective (algebraMap A B))
    (h : ∀ (p : Ideal A) [p.IsPrime],
      let T := AdicCompletion (maximalIdeal (Localization.AtPrime p))
        (Localization.AtPrime p) ⊗[A] (⊥ : Ideal A).ResidueField
      letI : Algebra (⊥ : Ideal A).ResidueField T := Algebra.TensorProduct.rightAlgebra
      Algebra.IsGeometricallyRegular (⊥ : Ideal A).ResidueField T)
    (p : Ideal B) [p.IsPrime] :
    let T := AdicCompletion (maximalIdeal (Localization.AtPrime p))
      (Localization.AtPrime p) ⊗[B] (⊥ : Ideal B).ResidueField
    letI : Algebra (⊥ : Ideal B).ResidueField T := Algebra.TensorProduct.rightAlgebra
    Algebra.IsGeometricallyRegular (⊥ : Ideal B).ResidueField T := by
  have hf := (quasiFinite_preserves_geometricallyRegular_formalFibers_and_isGRing
    (R := A) (S := B) (⊥ : Ideal B) p bot_le).1
  have hbot : Ideal.under A (⊥ : Ideal B) = ⊥ := by
    ext x
    change algebraMap A B x = 0 ↔ x = 0
    exact ⟨fun hx ↦ hinj (hx.trans (map_zero _).symm), fun hx ↦ hx ▸ map_zero _⟩
  have hfraction : ∀ (q : Ideal A) [q.IsPrime], q = ⊥ → IsFractionRing A q.ResidueField := by
    rintro q _ rfl
    infer_instance
  have := hfraction _ hbot
  exact hf (isGeometricallyRegular_genericFormalFiber_of_isFractionRing A
    (⊥ : Ideal A).ResidueField (Ideal.under A (⊥ : Ideal B)).ResidueField
    (p.under A) (h (p.under A)))

/-- A Cohen ring that is a domain has characteristic zero. -/
theorem charZero_of_isCohenRing (Λ : Type u) [CommRing Λ] [IsDomain Λ]
    [IsCohenRing Λ] : CharZero Λ := by
  obtain ⟨p, hp, hm⟩ := IsCohenRing.exists_prime_maximalIdeal_eq_span (R := Λ)
  have hzero : (p : Λ) ≠ 0 := fun hz ↦
    IsDiscreteValuationRing.not_a_field Λ (by rw [hm, hz, Ideal.span_singleton_eq_bot])
  have hunit : ¬ IsUnit (p : Λ) := fun hu ↦
    notMem_maximalIdeal.mpr hu (hm ▸ Ideal.mem_span_singleton_self _)
  apply (CharP.exists' Λ).resolve_right
  rintro ⟨q, ⟨hq⟩, _⟩
  rcases eq_or_ne p q with rfl | hne
  · exact hzero (CharP.cast_eq_zero Λ p)
  · exact hunit (isCoprime_zero_right.mp
      (CharP.cast_eq_zero Λ q ▸ ((Nat.coprime_primes hp hq).mpr hne).cast))

/-- The generic formal fibres of a regular ring of characteristic zero are geometrically regular. -/
private theorem isGeometricallyRegular_genericFormalFiber_of_charZero
    (A : Type u) (K : Type v) [CommRing A] [IsRegularRing A] [CharZero A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (q : Ideal A) [q.IsPrime] :
    let T := AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q) ⊗[A] K
    letI : Algebra K T := Algebra.TensorProduct.rightAlgebra
    Algebra.IsGeometricallyRegular K T := by
  have : CharZero K := IsFractionRing.charZero_of_isFractionRing A
  exact isGeometricallyRegular_genericFormalFiber_of_perfectField A K q

/-- If the generic formal fibres of power series rings over fields of positive characteristic are
geometrically regular, then every complete Noetherian local ring is a G-ring. -/
private theorem isGRing_of_genericFormalFibers_mvPowerSeries
    (hpower : ∀ (k : Type u) [Field k] (n p : ℕ) [Fact p.Prime] [CharP k p]
      (q : Ideal (MvPowerSeries (Fin n) k)) [q.IsPrime],
      let A := MvPowerSeries (Fin n) k
      let T := AdicCompletion (maximalIdeal (Localization.AtPrime q))
        (Localization.AtPrime q) ⊗[A] (⊥ : Ideal A).ResidueField
      letI : Algebra (⊥ : Ideal A).ResidueField T := Algebra.TensorProduct.rightAlgebra
      Algebra.IsGeometricallyRegular (⊥ : Ideal A).ResidueField T)
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsPrecomplete (maximalIdeal R) R] : IsGRing R := by
  apply isGRing_of_genericFormalFibers_completeLocalDomains ?_ R
  intro A _ _ _ _ _ p _
  have : IsAdicComplete (maximalIdeal A) A := ⟨⟩
  obtain ⟨n, Λ, hring, hdom, hcase, hreg, _, f, hinj, hfin, _⟩ :=
    IsLocalRing.exists_injective_finite_mvPowerSeries A
  let : CommRing Λ := hring
  have : IsDomain Λ := hdom
  have : IsRegularLocalRing (MvPowerSeries (Fin n) Λ) := hreg
  have : IsDomain (MvPowerSeries (Fin n) Λ) := IsRegularLocalRing.isDomain _
  let : Algebra (MvPowerSeries (Fin n) Λ) A := f.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin n) Λ) A := hfin
  apply isGeometricallyRegular_genericFormalFiber_of_finite hinj ?_ p
  intro q _
  have : IsRegularRing (MvPowerSeries (Fin n) Λ) := isRegularRing_of_isRegularLocalRing _
  rcases hcase with hfield | hcohen
  · let : Field Λ := hfield.toField
    rcases CharP.exists' Λ with hzero | ⟨ell, hell, hchar⟩
    · have : CharZero (MvPowerSeries (Fin n) Λ) :=
        charZero_of_injective_ringHom MvPowerSeries.C_injective
      exact isGeometricallyRegular_genericFormalFiber_of_charZero _ _ q
    · exact hpower Λ n ell q
  · have : CharZero Λ := charZero_of_isCohenRing Λ
    have : CharZero (MvPowerSeries (Fin n) Λ) :=
      charZero_of_injective_ringHom MvPowerSeries.C_injective
    exact isGeometricallyRegular_genericFormalFiber_of_charZero _ _ q

/-- A Noetherian local ring complete for its maximal-ideal-adic topology is a G-ring. -/
@[stacks 07PS]
theorem isGRing_of_isPrecomplete_maximalIdeal
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsPrecomplete (maximalIdeal R) R] : IsGRing R := by
  apply isGRing_of_genericFormalFibers_mvPowerSeries ?_ R
  intro k _ n p _ _ q _
  have : IsDomain (MvPowerSeries (Fin n) k) := {}
  exact isGeometricallyRegular_formalFiber_mvPolynomial_mvPowerSeries (m := 0) (n := n) k
    (MvPowerSeries (Fin n) k) (⊥ : Ideal (MvPowerSeries (Fin n) k)).ResidueField
    ((MvPolynomial.isEmptyAlgEquiv (MvPowerSeries (Fin n) k) (Fin 0)).symm.restrictScalars k) q

end

end
