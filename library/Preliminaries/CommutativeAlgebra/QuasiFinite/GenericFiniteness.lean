/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/QuasiFinite/GenericFiniteness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.QuasiFinite.Basic

/-!
# Generic finiteness

## Main results

* `Algebra.exists_localization_away_map_finite_of_mem_minimalPrimes_of_finite_primesOver`: for `S`
  of finite type over `R`, with finitely many primes over a minimal prime `𝔭` of `R`, there is
  `g ∉ 𝔭` such that `S_g` is finite over `R_g`.

## References

* [Stacks Project, Tag 02ML](https://stacks.math.columbia.edu/tag/02ML)
* [Stacks Project, Tag 0544](https://stacks.math.columbia.edu/tag/0544)
* [Stacks Project, Tag 0H8X](https://stacks.math.columbia.edu/tag/0H8X)
-/

@[expose] public section

namespace DCAG.QuasiFinite.GenericFiniteness

open Polynomial

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- An element satisfying a monic polynomial up to nilpotents is integral. -/
private lemma isIntegral_of_isNilpotent_aeval {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {x : A} {P : R[X]} (hP : P.Monic) (h : IsNilpotent (aeval x P)) :
    IsIntegral R x := by
  obtain ⟨e, he⟩ := h
  exact ⟨P ^ e, hP.pow e, by rw [← Polynomial.aeval_def, map_pow, he]⟩

/-- The extension of an ideal of nilpotents consists of nilpotents. See also [EGA, III 5.4.6]. -/
private lemma map_le_nilradical {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {I : Ideal A} (hI : I ≤ nilradical A) : I.map f ≤ nilradical B := by
  rw [Ideal.map_le_iff_le_comap]
  exact fun a ha ↦ (mem_nilradical.mp (hI ha)).map f

/-- If `B ⧸ IB` is a finite `A`-module for an ideal `I` of nilpotents of `A`, then `B` is integral
over `A`. -/
private lemma isIntegral_of_finite_quotient_of_le_nilradical {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] {I : Ideal A} (hI : I ≤ nilradical A)
    [Module.Finite A (B ⧸ I.map (algebraMap A B))] : Algebra.IsIntegral A B := by
  refine ⟨fun b ↦ ?_⟩
  obtain ⟨P, hP, hPe⟩ :=
    (Algebra.IsIntegral.of_finite A (B ⧸ I.map (algebraMap A B))).isIntegral
      (Ideal.Quotient.mk _ b)
  refine isIntegral_of_isNilpotent_aeval hP
    (mem_nilradical.mp (map_le_nilradical (algebraMap A B) hI ?_))
  have h2 : (Ideal.Quotient.mkₐ A (I.map (algebraMap A B))) (aeval b P) = 0 := by
    rw [← Polynomial.aeval_algHom_apply]; exact hPe
  exact Ideal.Quotient.eq_zero_iff_mem.mp h2

/-- If finitely many primes of an algebra of finite type lie over a prime, then the fibre is a
finite algebra over the residue field. -/
private lemma finite_fiber_of_finite_primesOver {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] (p : Ideal R) [p.IsPrime]
    (hfin : (p.primesOver S).Finite) : Module.Finite p.ResidueField (p.Fiber S) := by
  have := hfin.to_subtype
  have : Finite (PrimeSpectrum (p.Fiber S)) :=
    Finite.of_equiv _ (PrimeSpectrum.primesOverOrderIsoFiber R S p).toEquiv
  have : Algebra.QuasiFinite p.ResidueField (p.Fiber S) :=
    Algebra.QuasiFinite.iff_finite_comap_preimage_singleton.mpr fun _ ↦ Set.toFinite _
  exact Module.Finite.of_quasiFinite

/-- Let `R → S` be of finite type. If finitely many primes of `S` lie over a minimal prime `𝔭` of
`R`, then `S_𝔭` is integral over `R_𝔭`. -/
private lemma isIntegral_localization_of_mem_minimalPrimes {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] {𝔭 : Ideal R} [𝔭.IsPrime]
    (h𝔭 : 𝔭 ∈ minimalPrimes R) (hfin : (𝔭.primesOver S).Finite) :
    Algebra.IsIntegral (Localization 𝔭.primeCompl)
      (Localization (Algebra.algebraMapSubmonoid S 𝔭.primeCompl)) := by
  -- The fibre over `𝔭` is a finite `κ(𝔭)`-algebra, hence a finite `R_𝔭`-module.
  have : Module.Finite 𝔭.ResidueField (𝔭.Fiber S) := finite_fiber_of_finite_primesOver 𝔭 hfin
  have : Module.Finite (Localization 𝔭.primeCompl) (𝔭.Fiber S) :=
    Module.Finite.trans 𝔭.ResidueField _
  -- and `S_𝔭 ⧸ 𝔭S_𝔭` is that fibre.
  have : Module.Finite (Localization 𝔭.primeCompl)
      (Localization (Algebra.algebraMapSubmonoid S 𝔭.primeCompl) ⧸
        (IsLocalRing.maximalIdeal (Localization 𝔭.primeCompl)).map
          (algebraMap (Localization 𝔭.primeCompl)
            (Localization (Algebra.algebraMapSubmonoid S 𝔭.primeCompl)))) :=
    Module.Finite.equiv (AlgEquiv.extendScalarsOfIsLocalization (Localization 𝔭.primeCompl)
      𝔭.primeCompl ((Ideal.Fiber.algEquivQuotient (S := S) 𝔭).restrictScalars R)).toLinearEquiv
  -- Minimality of `𝔭` makes `𝔭R_𝔭` the nilradical of `R_𝔭`.
  have : Ring.KrullDimLE 0 (Localization 𝔭.primeCompl) :=
    Ring.KrullDimLE.of_isLocalization 𝔭 h𝔭 _
  exact isIntegral_of_finite_quotient_of_le_nilradical
    (Ring.KrullDimLE.nilradical_eq_maximalIdeal (Localization 𝔭.primeCompl)).ge

/-- If the image of `y : S` in the localization of `S` at a submonoid `M` of `R` is integral over
`R`, then `w • y` is integral over `R` for some `w ∈ M`. -/
private lemma exists_isIntegral_smul_of_isIntegral_algebraMap {R S T : Type*} [CommRing R]
    [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (M : Submonoid R) [IsLocalization (Algebra.algebraMapSubmonoid S M) T] {y : S}
    (h : IsIntegral R (algebraMap S T y)) :
    ∃ w : M, IsIntegral R ((w : R) • y) := by
  simp only [Algebra.smul_def]
  obtain ⟨P, hP, hPe⟩ := h
  have h0 : algebraMap S T (aeval y P) = 0 := by
    rw [← Polynomial.aeval_algebraMap_apply]; exact hPe
  obtain ⟨c, hc⟩ :=
    (IsLocalization.map_eq_zero_iff (Algebra.algebraMapSubmonoid S M) T _).mp h0
  obtain ⟨w, hwM, hwc⟩ := c.2
  rw [← hwc] at hc
  refine ⟨⟨w, hwM⟩, ?_⟩
  change IsIntegral R (algebraMap R S w * y)
  rcases Nat.eq_zero_or_pos P.natDegree with hd | hd
  · -- A constant monic equation forces `w = 0` in `S`.
    have hP1 : P = 1 := hP.natDegree_eq_zero.mp hd
    have hw0 : algebraMap R S w = 0 := by simpa [hP1] using hc
    rw [hw0, zero_mul]
    exact isIntegral_zero
  · refine ⟨P.scaleRoots w, (Polynomial.monic_scaleRoots_iff _).mpr hP, ?_⟩
    obtain ⟨d, hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [Polynomial.scaleRoots_eval₂_mul, hd', pow_succ, mul_assoc, ← Polynomial.aeval_def, hc,
      mul_zero]

/-- If the localization of `S` at a submonoid `M` of `R` is integral over that of `R`, then every
`x : S` has a multiple `w • x`, `w ∈ M`, that is integral over `R`. -/
private lemma exists_isIntegral_smul_of_isIntegral_localization {R S Rₘ Sₘ : Type*} [CommRing R]
    [CommRing S] [CommRing Rₘ] [CommRing Sₘ] [Algebra R S] [Algebra R Rₘ] [Algebra S Sₘ]
    [Algebra Rₘ Sₘ] [Algebra R Sₘ] [IsScalarTower R S Sₘ] [IsScalarTower R Rₘ Sₘ]
    (M : Submonoid R) [IsLocalization M Rₘ]
    [IsLocalization (Algebra.algebraMapSubmonoid S M) Sₘ] [Algebra.IsIntegral Rₘ Sₘ] (x : S) :
    ∃ w : M, IsIntegral R ((w : R) • x) := by
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Rₘ := Rₘ) M
    (algebraMap S Sₘ x) (Algebra.IsIntegral.isIntegral (R := Rₘ) _)
  obtain ⟨w, hw⟩ := exists_isIntegral_smul_of_isIntegral_algebraMap (T := Sₘ) M
    (y := (m : R) • x) (by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
      simpa [Submonoid.smul_def] using hm)
  exact ⟨w * m, by rw [Submonoid.coe_mul, mul_smul]; exact hw⟩

/-- If `r • x` is integral over `R` for a unit `r` of `R`, then so is `x`. -/
private lemma isIntegral_of_smul_of_isUnit {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {r : R} (hr : IsUnit r) {x : A} (h : IsIntegral R (r • x)) : IsIntegral R x := by
  obtain ⟨v, hv⟩ := hr.exists_left_inv
  simpa [smul_smul, hv] using h.smul v

/-- If `t` generates the `R`-algebra `S`, then its image generates the `R_g`-algebra `S_g`. -/
private lemma adjoin_image_eq_top_of_isLocalizationAway {R S Rg Sg : Type*} [CommRing R]
    [CommRing S] [CommRing Rg] [CommRing Sg] [Algebra R S] [Algebra R Rg] [Algebra S Sg]
    [Algebra Rg Sg] [Algebra R Sg] [IsScalarTower R S Sg] [IsScalarTower R Rg Sg]
    {t : Set S} (ht : Algebra.adjoin R t = ⊤) (g : R) [IsLocalization.Away g Rg]
    [IsLocalization.Away (algebraMap R S g) Sg] :
    Algebra.adjoin Rg (algebraMap S Sg '' t) = ⊤ := by
  set T := Algebra.adjoin Rg (algebraMap S Sg '' t)
  have himage (y : S) : algebraMap S Sg y ∈ T := by
    have h1 : Algebra.adjoin R t ≤ (T.restrictScalars R).comap (IsScalarTower.toAlgHom R S Sg) :=
      Algebra.adjoin_le fun x hx ↦ Algebra.subset_adjoin ⟨x, hx, rfl⟩
    rw [ht] at h1
    exact h1 Algebra.mem_top
  refine top_unique fun z _ ↦ ?_
  obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj (algebraMap R S g) z
  have hg : algebraMap S Sg (algebraMap R S g) = algebraMap Rg Sg (algebraMap R Rg g) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hAB : (algebraMap Rg Sg (IsLocalization.Away.invSelf g)) ^ n *
      (algebraMap Rg Sg (algebraMap R Rg g)) ^ n = 1 := by
    rw [← mul_pow, mul_comm, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, one_pow]
  have hz : z = algebraMap Rg Sg (IsLocalization.Away.invSelf g ^ n) * algebraMap S Sg y := by
    rw [← hy, hg, map_pow, ← mul_assoc, mul_comm _ z, mul_assoc, hAB, mul_one]
  rw [hz]
  exact T.mul_mem (T.algebraMap_mem _) (himage y)

/-- Let `S` be generated as an `R`-algebra by a finite set `t`. If `g • x` is integral over `R` for
all `x ∈ t`, then `R_g → S_g` is finite. -/
private lemma finite_awayMap_of_isIntegral_smul {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {t : Set S} (ht : Algebra.adjoin R t = ⊤) (htfin : t.Finite) (g : R)
    (hgt : ∀ x ∈ t, IsIntegral R (g • x)) (Rg Sg : Type*) [CommRing Rg] [CommRing Sg]
    [Algebra R Rg] [Algebra S Sg] [IsLocalization.Away g Rg]
    [IsLocalization.Away (algebraMap R S g) Sg] :
    (IsLocalization.Away.map Rg Sg (algebraMap R S) g).Finite := by
  let _ : Algebra R Sg := ((algebraMap S Sg).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S Sg := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra Rg Sg := (IsLocalization.Away.map Rg Sg (algebraMap R S) g).toAlgebra
  have : IsScalarTower R Rg Sg := IsScalarTower.of_algebraMap_eq' (by
    change (algebraMap S Sg).comp (algebraMap R S) =
      (IsLocalization.Away.map Rg Sg (algebraMap R S) g).comp (algebraMap R Rg)
    exact (IsLocalization.map_comp _).symm)
  have hint : ∀ z ∈ algebraMap S Sg '' t, IsIntegral Rg z := by
    rintro _ ⟨x, hx, rfl⟩
    refine isIntegral_of_smul_of_isUnit (IsLocalization.Away.algebraMap_isUnit (S := Rg) g) ?_
    rw [IsScalarTower.algebraMap_smul Rg]
    simpa using ((hgt x hx).map (IsScalarTower.toAlgHom R S Sg)).tower_top (A := Rg)
  have hfin : Module.Finite Rg (Algebra.adjoin Rg (algebraMap S Sg '' t)) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (htfin.image _) hint
  rw [adjoin_image_eq_top_of_isLocalizationAway ht g] at hfin
  exact Module.Finite.equiv Subalgebra.topEquiv.toLinearEquiv

/-- Let `R → S` be of finite type and let `𝔭` be a minimal prime of `R` over which finitely many
primes of `S` lie. Then `R_g → S_g` is finite for some `g ∉ 𝔭`. -/
@[stacks 02ML]
theorem
    _root_.Algebra.exists_localization_away_map_finite_of_mem_minimalPrimes_of_finite_primesOver
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S] {𝔭 : Ideal R}
    (h𝔭 : 𝔭 ∈ minimalPrimes R) (hfin : (𝔭.primesOver S).Finite) :
    ∃ g ∉ 𝔭, ∀ (Rg Sg : Type*) [CommRing Rg] [CommRing Sg] [Algebra R Rg] [Algebra S Sg]
      [IsLocalization.Away g Rg] [IsLocalization.Away (algebraMap R S g) Sg],
      (IsLocalization.Away.map Rg Sg (algebraMap R S) g).Finite := by
  classical
  have : 𝔭.IsPrime := h𝔭.1.1
  have : Algebra.IsIntegral (Localization 𝔭.primeCompl)
      (Localization (Algebra.algebraMapSubmonoid S 𝔭.primeCompl)) :=
    isIntegral_localization_of_mem_minimalPrimes h𝔭 hfin
  choose w hw using fun x : S ↦ exists_isIntegral_smul_of_isIntegral_localization
    (Rₘ := Localization 𝔭.primeCompl)
    (Sₘ := Localization (Algebra.algebraMapSubmonoid S 𝔭.primeCompl)) 𝔭.primeCompl x
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType R S›.out
  -- One denominator per generator; their product is the `g` of the statement.
  refine ⟨∏ x ∈ s, (w x : R), Submonoid.prod_mem _ fun x _ ↦ (w x).2,
    fun Rg Sg _ _ _ _ _ _ ↦
      finite_awayMap_of_isIntegral_smul hs s.finite_toSet _ (fun x hx ↦ ?_) Rg Sg⟩
  rw [← Finset.prod_erase_mul s _ hx, mul_smul]
  exact (hw x).smul _

end DCAG.QuasiFinite.GenericFiniteness
