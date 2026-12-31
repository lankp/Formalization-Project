/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DiscreteValuationRing/Existence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.KrullDimension.Field
public import Preliminaries.CommutativeAlgebra.IntegralClosure.DedekindDomain
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.DominatingDimOne
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Integral
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Discrete valuation rings that dominate a Noetherian local domain

## Main results

* `exists_isDiscreteValuationRing_isFractionRing_of_not_isField`: for a Noetherian local domain `R`,
  not a field, with fraction field `K`, and a finitely generated extension `L/K`, some discrete
  valuation ring with fraction field `L` dominates `R`.

## References

* [Stacks Project, Tag 00PH](https://stacks.math.columbia.edu/tag/00PH)
-/

@[expose] public section

namespace DCAG.DiscreteValuationRing.Existence

open IsLocalRing

/-- The structure map of a `B`-subalgebra `A` of `L`, read over a base ring `R` of `B`, factors
through `B`. -/
private theorem algebraMap_restrictScalars_eq {R B L : Type*} [CommRing R] [CommRing B]
    [CommRing L] [Algebra R B] [Algebra B L] [Algebra R L] [IsScalarTower R B L]
    (A : Subalgebra B L) :
    algebraMap R ↥(Subalgebra.restrictScalars R A) = (algebraMap B ↥A).comp (algebraMap R B) := by
  ext r
  exact IsScalarTower.algebraMap_apply R B L r

/-- If `R → T` is injective and factors through `S`, then `R → S` is injective. -/
private theorem injective_algebraMap_of_isScalarTower (R S T : Type*) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [FaithfulSMul R T] : Function.Injective (algebraMap R S) :=
  .of_comp (f := algebraMap S T) (by
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
    exact FaithfulSMul.algebraMap_injective R T)

/-- An ideal which contracts to the maximal ideal of a local ring `R` along an injective map is
nonzero, unless `R` is a field. -/
private theorem ne_bot_of_comap_eq_maximalIdeal {R A : Type*} [CommRing R] [IsLocalRing R]
    [CommRing A] (f : R →+* A) (hf : Function.Injective f) {I : Ideal A}
    (h : I.comap f = maximalIdeal R) (hR : ¬ IsField R) : I ≠ ⊥ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hb ↦ hR (IsLocalRing.isField_iff_maximalIdeal_eq.2 hb))
  rw [← h, Ideal.mem_comap] at ha
  exact fun hI ↦ ha0 (hf (by rw [map_zero]; exact Ideal.mem_bot.mp (hI ▸ ha)))

/-- A localization of `S` at a prime contracting to the maximal ideal of a local ring `R`
dominates `R`. -/
private theorem isLocalHom_algebraMap_of_comap_eq_maximalIdeal {R S : Type*} [CommRing R]
    [IsLocalRing R] [CommRing S] [Algebra R S] (D : Type*) [CommRing D] [Algebra S D]
    [Algebra R D] [IsScalarTower R S D] {𝔮 : Ideal S} [𝔮.IsPrime] [IsLocalization.AtPrime D 𝔮]
    (h : 𝔮.comap (algebraMap R S) = maximalIdeal R) : IsLocalHom (algebraMap R D) := by
  refine ⟨fun r hu ↦ ?_⟩
  rw [IsScalarTower.algebraMap_apply R S D, IsLocalization.AtPrime.isUnit_to_map_iff D 𝔮] at hu
  rw [← IsLocalRing.notMem_maximalIdeal, ← h]
  exact hu

/-- Denominators can be cleared in an adjunction: if `K` is the fraction field of `R` then every
element of `K[t]` has a nonzero `R`-multiple in `R[t]`. -/
private theorem exists_ne_zero_mul_mem_adjoin
    (R : Type*) [CommRing R] [IsDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] {F : Type*} [CommRing F] [Algebra K F] [Algebra R F]
    [IsScalarTower R K F] (t : Set F) {u : F} (hu : u ∈ Algebra.adjoin K t) :
    ∃ d : R, d ≠ 0 ∧ algebraMap R F d * u ∈ Algebra.adjoin R t := by
  induction hu using Algebra.adjoin_induction with
  | mem w hw => exact ⟨1, one_ne_zero, by simpa using Algebra.subset_adjoin hw⟩
  | algebraMap c =>
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) c
      refine ⟨(b : R), nonZeroDivisors.coe_ne_zero b, ?_⟩
      have e : algebraMap R F (b : R) * algebraMap K F c = algebraMap R F a := by
        rw [IsScalarTower.algebraMap_apply R K F (b : R), IsScalarTower.algebraMap_apply R K F a,
          ← map_mul, mul_comm, hab]
      rw [e]
      exact Subalgebra.algebraMap_mem _ a
  | add w₁ w₂ _ _ ih₁ ih₂ =>
      obtain ⟨d₁, hd₁, h₁⟩ := ih₁
      obtain ⟨d₂, hd₂, h₂⟩ := ih₂
      refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
      have e : algebraMap R F (d₁ * d₂) * (w₁ + w₂)
          = algebraMap R F d₂ * (algebraMap R F d₁ * w₁)
            + algebraMap R F d₁ * (algebraMap R F d₂ * w₂) := by
        rw [map_mul]; ring
      rw [e]
      exact add_mem (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) h₁)
        (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) h₂)
  | mul w₁ w₂ _ _ ih₁ ih₂ =>
      obtain ⟨d₁, hd₁, h₁⟩ := ih₁
      obtain ⟨d₂, hd₂, h₂⟩ := ih₂
      refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
      have e : algebraMap R F (d₁ * d₂) * (w₁ * w₂)
          = (algebraMap R F d₁ * w₁) * (algebraMap R F d₂ * w₂) := by
        rw [map_mul]; ring
      rw [e]
      exact Subalgebra.mul_mem _ h₁ h₂

/-- A set of generators of an intermediate field `F/K`, read inside `F`, generates `F`. -/
private theorem adjoin_eq_top_of_image {K L : Type*} [Field K] [Field L] [Algebra K L]
    {F : IntermediateField K L} {t : Set ↥F}
    (ht : IntermediateField.adjoin K (F.val '' t) = F) :
    IntermediateField.adjoin K t = ⊤ := by
  have h1 : (IntermediateField.adjoin K t).map F.val = F := by
    rw [IntermediateField.adjoin_map, ht]
  ext z
  simp only [IntermediateField.mem_top, iff_true]
  have h2 : (z : L) ∈ (IntermediateField.adjoin K t).map F.val := by rw [h1]; exact z.2
  obtain ⟨w, hw, hwz⟩ := h2
  have hw' : w ∈ IntermediateField.adjoin K t := hw
  exact Subtype.ext hwz ▸ hw'

/-- If `K` is the fraction field of `R` and the field `F` is generated over `K` by a set `t`,
then `F` is the fraction field of `R[t]`. -/
private theorem isFractionRing_adjoin
    (R : Type*) [CommRing R] [IsDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] {F : Type*} [Field F] [Algebra K F] [Algebra R F]
    [IsScalarTower R K F] {t : Set F} (ht : IntermediateField.adjoin K t = ⊤) :
    IsFractionRing ↥(Algebra.adjoin R t) F := by
  have : FaithfulSMul R F := .trans R K F
  refine IsFractionRing.of_field _ _ fun z ↦ ?_
  obtain ⟨r, hr, s, hs, hz⟩ := IntermediateField.mem_adjoin_iff_div.mp
    (ht ▸ IntermediateField.mem_top (F := K) (x := z))
  obtain ⟨d₁, hd₁, hm₁⟩ := exists_ne_zero_mul_mem_adjoin R K t hr
  obtain ⟨d₂, hd₂, hm₂⟩ := exists_ne_zero_mul_mem_adjoin R K t hs
  have hd : algebraMap R F (d₁ * d₂) ≠ 0 := by
    simpa using (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R F)).2
      (mul_ne_zero hd₁ hd₂)
  refine ⟨⟨algebraMap R F (d₁ * d₂) * r, ?_⟩, ⟨algebraMap R F (d₁ * d₂) * s, ?_⟩, ?_⟩
  · rw [map_mul, mul_comm (algebraMap R F d₁), mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hm₁
  · rw [map_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hm₂
  · rw [hz]
    exact (mul_div_mul_left _ _ hd).symm

/-- In a domain of dimension at most one, nonzero primes are maximal. -/
private theorem dimensionLEOne_of_krullDimLE_one (A : Type*) [CommRing A] [IsDomain A]
    [Ring.KrullDimLE 1 A] : Ring.DimensionLEOne A :=
  ⟨fun hp hpp ↦ Ring.krullDimLE_one_iff_of_isPrime_bot.mp ‹_› _ hp hpp⟩

/-- The integral closure of a one-dimensional Noetherian domain `B` in a finite extension of its
field of fractions is a Dedekind domain. -/
private theorem isDedekindDomain_integralClosure
    (B : Type*) [CommRing B] [IsDomain B] [IsNoetherianRing B]
    (K : Type*) [Field K] [Algebra B K] [IsFractionRing B K]
    (L : Type*) [Field L] [Algebra K L] [Module.Finite K L] [Algebra B L]
    [IsScalarTower B K L] (hdim : ringKrullDim B = 1) :
    IsDedekindDomain ↥(integralClosure B L) := by
  have : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.2 (by rw [hdim]; exact_mod_cast le_rfl)
  have : Ring.DimensionLEOne B := dimensionLEOne_of_krullDimLE_one B
  exact (IsIntegralClosure.isDedekindDomain_and_comap_surjective_and_quasiFinite
    B K L ↥(integralClosure B L)).1

/-- Let `B` be a Noetherian local domain of dimension one with field of fractions `K`, and `L/K` a
finite extension. Then a discrete valuation ring with field of fractions `L` dominates `B`. -/
private theorem exists_isDiscreteValuationRing_of_ringKrullDim_eq_one
    (B : Type*) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsLocalRing B]
    (K : Type*) [Field K] [Algebra B K] [IsFractionRing B K]
    (L : Type*) [Field L] [Algebra K L] [Module.Finite K L]
    [Algebra B L] [IsScalarTower B K L] (hdim : ringKrullDim B = 1) :
    ∃ A : Subalgebra B L, IsDiscreteValuationRing A ∧ IsFractionRing A L ∧
      IsLocalHom (algebraMap B A) := by
  have hB : ¬ IsField B := fun h ↦ by
    rw [ringKrullDim_eq_zero_of_isField h] at hdim
    simp at hdim
  let C := integralClosure B L
  have : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  have : IsDedekindDomain C := isDedekindDomain_integralClosure B K L hdim
  have : FaithfulSMul B L := .trans B K L
  have hinj : Function.Injective (algebraMap B C) := injective_algebraMap_of_isScalarTower _ _ L
  obtain ⟨Q, hQ⟩ := RingHom.IsIntegral.comap_surjective (f := algebraMap B C)
    (fun w ↦ Algebra.IsIntegral.isIntegral w) hinj ⟨maximalIdeal B, inferInstance⟩
  have hcomap : Q.asIdeal.comap (algebraMap B C) = maximalIdeal B :=
    congrArg PrimeSpectrum.asIdeal hQ
  let D : Subalgebra C L := Localization.subalgebra.ofField L Q.asIdeal.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors Q.asIdeal)
  have : IsLocalization.AtPrime D Q.asIdeal := Localization.subalgebra.isLocalization_ofField ..
  have : IsDiscreteValuationRing D :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C
      (ne_bot_of_comap_eq_maximalIdeal _ hinj hcomap hB) D
  refine ⟨D.restrictScalars B, ‹_›, inferInstanceAs (IsFractionRing D L), ?_⟩
  rw [algebraMap_restrictScalars_eq, ← IsScalarTower.algebraMap_eq B C D]
  exact isLocalHom_algebraMap_of_comap_eq_maximalIdeal D hcomap

/-- Let `R` be a Noetherian local domain that is not a field, with field of fractions `K`, and `L/K`
a finite extension. Then a discrete valuation ring with field of fractions `L` dominates `R`. -/
private theorem exists_isDiscreteValuationRing_of_module_finite
    (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (L : Type*) [Field L] [Algebra K L] [Module.Finite K L]
    [Algebra R L] [IsScalarTower R K L] (hR : ¬ IsField R) :
    ∃ A : Subalgebra R L, IsDiscreteValuationRing A ∧ IsFractionRing A L ∧
      IsLocalHom (algebraMap R A) := by
  obtain ⟨R', hle, hnoeth, hdim, -⟩ := exists_localSubring_isNoetherian_ringKrullDim_eq_one R K hR
  obtain ⟨hRB, hloc⟩ := LocalSubring.le_def.mp hle
  let B := R'.toSubring
  have : IsLocalRing B := R'.isLocalRing
  have : IsNoetherianRing B := hnoeth
  let : Algebra R B := algebraOfRange B hRB
  have : IsScalarTower R B K := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra B L := ((algebraMap K L).comp (algebraMap B K)).toAlgebra
  have : IsScalarTower B K L := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R B L := .of_algebraMap_eq fun r ↦ IsScalarTower.algebraMap_apply R K L r
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  have : IsFractionRing B K := IsFractionRing.of_field _ _ fun z ↦ by
    obtain ⟨a, b, -, hz⟩ := IsFractionRing.div_surjective (A := R) z
    exact ⟨⟨algebraMap R K a, hRB ⟨a, rfl⟩⟩, ⟨algebraMap R K b, hRB ⟨b, rfl⟩⟩, hz.symm⟩
  obtain ⟨A, hA, hA', hA''⟩ := exists_isDiscreteValuationRing_of_ringKrullDim_eq_one B K L hdim
  refine ⟨A.restrictScalars R, hA, hA', ?_⟩
  rw [algebraMap_restrictScalars_eq]
  exact ⟨fun r hu ↦ isUnit_of_isUnit_range R K r (hloc.map_nonunit _ (hA''.map_nonunit _ hu))⟩

/-- Let `R` be a local ring, `F` a field that contains it, and `S` a Noetherian ring with
`R ⊆ S ⊆ F` and field of fractions `F` that has a prime over the maximal ideal of `R`. Let `L/F` be
a finite extension. Then a discrete valuation ring with field of fractions `L` dominates `R`. -/
private theorem exists_isDiscreteValuationRing_of_isPrime_comap
    (R : Type*) [CommRing R] [IsLocalRing R]
    (F : Type*) [Field F] [Algebra R F] [FaithfulSMul R F]
    (L : Type*) [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra R L] [IsScalarTower R F L]
    (S : Subalgebra R F) [IsNoetherianRing ↥S] [IsFractionRing ↥S F]
    (𝔫 : Ideal ↥S) [𝔫.IsPrime] (h𝔫 : 𝔫.comap (algebraMap R ↥S) = maximalIdeal R)
    (hR : ¬ IsField R) :
    ∃ A : Subalgebra R L, IsDiscreteValuationRing A ∧ IsFractionRing A L ∧
      IsLocalHom (algebraMap R A) := by
  set D : Subalgebra ↥S F :=
    Localization.subalgebra.ofField F 𝔫.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors 𝔫)
  have hDloc : IsLocalization.AtPrime ↥D 𝔫 :=
    Localization.subalgebra.isLocalization_ofField F 𝔫.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors 𝔫)
  have : IsLocalRing ↥D := IsLocalization.AtPrime.isLocalRing ↥D 𝔫
  have : IsNoetherianRing ↥D := IsLocalization.isNoetherianRing 𝔫.primeCompl ↥D ‹_›
  have hlocRD : IsLocalHom (algebraMap R ↥D) :=
    isLocalHom_algebraMap_of_comap_eq_maximalIdeal ↥D h𝔫
  have hinjRD : Function.Injective (algebraMap R ↥D) :=
    injective_algebraMap_of_isScalarTower R _ F
  have hDnotField : ¬ IsField ↥D := fun hfield ↦
    ne_bot_of_comap_eq_maximalIdeal _ hinjRD (maximalIdeal_comap _) hR
      (IsLocalRing.isField_iff_maximalIdeal_eq.1 hfield)
  obtain ⟨A, hA1, hA2, hA3⟩ :=
    exists_isDiscreteValuationRing_of_module_finite ↥D F L hDnotField
  refine ⟨Subalgebra.restrictScalars R A, hA1, hA2, ?_⟩
  rw [algebraMap_restrictScalars_eq]
  exact ⟨fun r hu ↦ hlocRD.map_nonunit r (hA3.map_nonunit _ hu)⟩

/-- Let `y` be algebraically independent over a local ring `R`. Then some prime of `R[y]` lies over
the maximal ideal of `R`. -/
private theorem exists_isPrime_comap_eq_maximalIdeal_of_algebraicIndependent {R F ι : Type*}
    [CommRing R] [IsLocalRing R] [CommRing F] [Algebra R F] {y : ι → F}
    (hy : AlgebraicIndependent R y) :
    ∃ 𝔫 : Ideal (Algebra.adjoin R (Set.range y)), 𝔫.IsPrime ∧
      𝔫.comap (algebraMap R _) = maximalIdeal R := by
  let φ : Algebra.adjoin R (Set.range y) →ₐ[R] ResidueField R :=
    (MvPolynomial.aeval 0).comp (hy.aevalEquiv.symm : _ →ₐ[R] MvPolynomial ι R)
  refine ⟨RingHom.ker φ, RingHom.ker_isPrime _, ?_⟩
  ext r
  simp only [Ideal.mem_comap, RingHom.mem_ker, φ.commutes]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Let `R` be a Noetherian local domain that is not a field, with field of fractions `K`, and `L/K`
a finitely generated field extension. Then there is a discrete valuation ring `R ⊆ A ⊆ L` with field
of fractions `L` that dominates `R`. -/
@[stacks 00PH,
  ega "II 7.1.7",
  ega "IV 15.1.1.6" "DVR dom. A, frac field K",
  ega "II 7.1.2" "special case"]
theorem _root_.exists_isDiscreteValuationRing_isFractionRing_of_not_isField
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {L : Type*} [Field L] [Algebra K L] [Algebra.EssFiniteType K L]
    [Algebra R L] [IsScalarTower R K L] (hR : ¬ IsField R) :
    ∃ A : Subalgebra R L, IsDiscreteValuationRing A ∧ IsFractionRing A L ∧
      IsLocalHom (algebraMap R A) := by
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis K L
  let F : IntermediateField K L := IntermediateField.adjoin K (Set.range ((↑) : s → L))
  have : Algebra.IsAlgebraic F L := hs.isAlgebraic_field
  have : Algebra.EssFiniteType F L := .of_comp K F L
  have : FiniteDimensional F L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K F := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R F L := .of_algebraMap_eq fun r ↦ by
    exact IsScalarTower.algebraMap_apply R K L r
  have : FaithfulSMul R F := .trans R K F
  -- the transcendence basis, viewed inside `F`
  let y : s → F := fun i ↦ ⟨i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have hF : F.val ∘ y = ((↑) : s → L) := rfl
  have hy : AlgebraicIndependent R y :=
    (AlgebraicIndependent.of_comp F.val (hF ▸ hs.1)).restrictScalars (IsFractionRing.injective R K)
  have : IsNoetherianRing (Algebra.adjoin R (Set.range y)) :=
    isNoetherianRing_of_ringEquiv _ hy.aevalEquiv.toRingEquiv
  have : IsFractionRing (Algebra.adjoin R (Set.range y)) F := isFractionRing_adjoin R K
    (adjoin_eq_top_of_image (by rw [← Set.range_comp, hF]))
  obtain ⟨𝔫, _, h𝔫⟩ := exists_isPrime_comap_eq_maximalIdeal_of_algebraicIndependent hy
  exact exists_isDiscreteValuationRing_of_isPrime_comap R F L _ 𝔫 h𝔫 hR

end DCAG.DiscreteValuationRing.Existence
