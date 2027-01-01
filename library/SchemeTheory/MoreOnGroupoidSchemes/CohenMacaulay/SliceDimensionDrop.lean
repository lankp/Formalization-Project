/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/SliceDimensionDrop.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Sober.Defs
import SchemeTheory.MoreOnMorphisms.LocalRing

/-!
# Quotients of a Cohen–Macaulay local ring by an element of an ideal

## Main results

* `Ideal.exists_mem_forall_notMem_of_finite`: prime avoidance.
* `Module.IsMaximalCohenMacaulay.exists_mem_isSMulRegular_map_quotient_isMaximalCohenMacaulay`: an
  ideal `I` with `dim(R / IR) < dim(R)` has an element `f` that is a nonzerodivisor on the
  Cohen–Macaulay local ring `R`, with `R / fR` Cohen–Macaulay of dimension `dim(R) - 1`.

## References

* [Stacks Project, Tag 00DS](https://stacks.math.columbia.edu/tag/00DS)
* [Stacks Project, Tag 00NA](https://stacks.math.columbia.edu/tag/00NA)
* [Stacks Project, Tag 02JN](https://stacks.math.columbia.edu/tag/02JN)
* [Stacks Project, Tag 0461](https://stacks.math.columbia.edu/tag/0461)
* [Stacks Project, Tag 0B52](https://stacks.math.columbia.edu/tag/0B52)
-/

@[expose] public section

universe u

/-- **Prime avoidance.** An ideal that is contained in none of finitely many primes has an element
that lies in none of them. -/
theorem Ideal.exists_mem_forall_notMem_of_finite {A : Type u} [CommRing A] {I : Ideal A}
    {S : Set (Ideal A)} (hfin : S.Finite) (hprime : ∀ p ∈ S, p.IsPrime)
    (hnle : ∀ p ∈ S, ¬I ≤ p) : ∃ f ∈ I, ∀ p ∈ S, f ∉ p := by
  classical
  rcases hfin.toFinset.eq_empty_or_nonempty with hempty | ⟨p₀, hp₀⟩
  · refine ⟨0, I.zero_mem, fun p hp ↦ ?_⟩
    exact absurd (hfin.mem_toFinset.mpr hp) (by simp [hempty])
  · have hiff := Ideal.subset_union_prime (s := hfin.toFinset) (f := id) p₀ p₀
      (fun q hq _ _ ↦ hprime q (hfin.mem_toFinset.mp hq)) (I := I)
    have hnotsub : ¬((I : Set A) ⊆ ⋃ q ∈ (hfin.toFinset : Set (Ideal A)), (id q : Set A)) := by
      intro hsub
      obtain ⟨q, hq, hle⟩ := hiff.mp hsub
      exact hnle q (hfin.mem_toFinset.mp hq) hle
    obtain ⟨f, hfI, hfnot⟩ := Set.not_subset.mp hnotsub
    refine ⟨f, hfI, fun p hp hmem ↦ hfnot ?_⟩
    simp only [Set.mem_iUnion, id]
    exact ⟨p, by simpa using hfin.mem_toFinset.mpr hp, hmem⟩

open scoped Pointwise in
/-- Let `R` be a Noetherian local ring and `x ∈ 𝔪_R` in no minimal prime. Then `dim(R / xR) + 1 =
dim(R)`. -/
@[stacks 00KW "equality outside the minimal primes"]
theorem ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {x : R}
    (hx : x ∈ IsLocalRing.maximalIdeal R) (hn : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  have hann : Module.annihilator R R = ⊥ :=
    Module.annihilator_eq_bot.2 (inferInstance : FaithfulSMul R R)
  have hsmul : Ideal.span {x} = x • (⊤ : Ideal R) := by
    simp [← Submodule.ideal_span_singleton_smul]
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquivAlgOfEq R hsmul).toRingEquiv,
    ← Module.supportDim_quotient_eq_ringKrullDim, ← Module.supportDim_self_eq_ringKrullDim]
  exact Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal
    (by rw [hann]; exact hn) hx

/-- Let `R` be a Cohen–Macaulay local ring and `x ∈ 𝔪_R` in no minimal prime. Then `x` is a regular
sequence. -/
theorem Module.IsMaximalCohenMacaulay.isRegular_singleton_of_notMem_minimalPrimes
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hR : Module.IsMaximalCohenMacaulay R R) {x : R}
    (hx : x ∈ IsLocalRing.maximalIdeal R) (hn : ∀ p ∈ minimalPrimes R, x ∉ p) :
    RingTheory.Sequence.IsRegular R [x] := by
  refine (hR.isRegular_iff_ringKrullDim_add_length_eq_ringKrullDim [x] (by simpa using hx)).1.mpr
    ?_
  rw [Ideal.ofList_singleton]
  simpa using
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes hx hn

/-- Let `R` be a Cohen–Macaulay local ring and `x ∈ 𝔪_R` in no minimal prime. Then `x` is a
nonzerodivisor. -/
theorem Module.IsMaximalCohenMacaulay.isSMulRegular_of_notMem_minimalPrimes
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hR : Module.IsMaximalCohenMacaulay R R) {x : R}
    (hx : x ∈ IsLocalRing.maximalIdeal R) (hn : ∀ p ∈ minimalPrimes R, x ∉ p) :
    IsSMulRegular R x :=
  ((RingTheory.Sequence.isRegular_cons_iff R x []).mp
    (hR.isRegular_singleton_of_notMem_minimalPrimes hx hn)).1

/-- Let `R` be a Cohen–Macaulay local ring and `x ∈ 𝔪_R` in no minimal prime. Then `R / xR` is a
Cohen–Macaulay local ring of dimension `dim(R) - 1`. -/
theorem Module.IsMaximalCohenMacaulay.quotient_span_singleton_of_notMem_minimalPrimes
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hR : Module.IsMaximalCohenMacaulay R R) {x : R}
    (hx : x ∈ IsLocalRing.maximalIdeal R) (hn : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ∃ _ : IsLocalRing (R ⧸ Ideal.span {x}),
      Module.IsMaximalCohenMacaulay (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x}) ∧
        ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  have htake : ([x] : List R).take 1 = [x] := rfl
  have key :=
    ((hR.isRegular_iff_ringKrullDim_add_length_eq_ringKrullDim [x] (by simpa using hx)).2
      (hR.isRegular_singleton_of_notMem_minimalPrimes hx hn)).2 1 (by simp)
  rw [htake] at key
  rw [← Ideal.ofList_singleton]
  obtain ⟨hloc, hcm, hdim⟩ := key
  exact ⟨hloc, hcm, by simpa using hdim⟩

/-- Let `R` be a Cohen–Macaulay local ring, `u : A ⟶ R` a homomorphism and `I ⊆ A` an ideal with
`dim(R / u(I)R) < dim(R)`.  Then `I` has an element whose image lies in no minimal prime of `R`. -/
@[stacks 0461 "in the proof: an element outside the minimal primes"]
theorem Module.IsMaximalCohenMacaulay.exists_mem_notMem_minimalPrimes_of_ringKrullDim_quotient_lt
    {A R : Type u} [CommRing A] [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hR : Module.IsMaximalCohenMacaulay R R) (u : A →+* R) (I : Ideal A)
    (hlt : ringKrullDim (R ⧸ I.map u) < ringKrullDim R) :
    ∃ f ∈ I, ∀ p ∈ minimalPrimes R, u f ∉ p := by
  classical
  -- Each minimal prime `p` of `R` has `dim(R/p) = dim(R)`, by Lemma 00NA at `height p = 0`.
  have hequi : ∀ p ∈ minimalPrimes R, ringKrullDim (R ⧸ p) = ringKrullDim R := by
    intro p hp
    have : p.IsPrime := hp.isPrime
    have hheight : p.height = 0 := Ideal.height_eq_zero_iff.mpr hp
    rw [hR.ringKrullDim_eq_height_add_ringKrullDim_quotient p, hheight]
    simp
  -- Hence `I` is contained in no `u⁻¹(p)`: that would make `R/p` a quotient of `R/u(I)R`.
  have hnle : ∀ q ∈ Ideal.comap u '' minimalPrimes R, ¬I ≤ q := by
    rintro q ⟨p, hp, rfl⟩ hle
    have hmap : I.map u ≤ p := Ideal.map_le_iff_le_comap.mpr hle
    have hquot : ringKrullDim (R ⧸ p) ≤ ringKrullDim (R ⧸ I.map u) :=
      ringKrullDim_le_of_surjective (Ideal.Quotient.factor hmap)
        (Ideal.Quotient.factor_surjective hmap)
    exact absurd (hequi p hp ▸ hquot) (not_le.mpr hlt)
  -- Prime avoidance over the finitely many primes `u⁻¹(p)`.
  obtain ⟨f, hfI, hf⟩ :=
    Ideal.exists_mem_forall_notMem_of_finite (I := I)
      ((minimalPrimes.finite_of_isNoetherianRing R).image _)
      (fun q hq ↦ by
        obtain ⟨p, hp, rfl⟩ := hq
        have : p.IsPrime := hp.isPrime
        exact Ideal.comap_isPrime u p)
      hnle
  exact ⟨f, hfI, fun p hp hmem ↦ hf _ ⟨p, hp, rfl⟩ hmem⟩

/-- If `a` is a natural number in `WithBot ℕ∞`, then `a < a + 1`. -/
private lemma lt_add_one_of_ne_bot_of_ne_top {a : WithBot ℕ∞} (hbot : a ≠ ⊥) (htop : a ≠ ⊤) :
    a < a + 1 := by
  obtain ⟨b, rfl⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have hb : b ≠ ⊤ := fun h ↦ htop (by rw [h, WithBot.coe_top])
  rw [show (1 : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) from rfl, ← WithBot.coe_add,
    WithBot.coe_lt_coe]
  exact (ENat.lt_add_one_iff hb).mpr le_rfl

/-- Let `R` be a Cohen–Macaulay local ring, `u : A ⟶ R` a homomorphism and `I ⊆ A` an ideal with
`u(I)R ⊆ 𝔪_R` and `dim(R / u(I)R) < dim(R)`. Then there is `f ∈ I` such that `u(f)` is a
nonzerodivisor and `R / u(f)R` is a Cohen–Macaulay local ring of dimension `dim(R) - 1`. -/
@[stacks 0461 "in the proof: a nonzerodivisor for a homomorphism to a local ring"]
theorem Module.IsMaximalCohenMacaulay.exists_mem_isSMulRegular_map_quotient_isMaximalCohenMacaulay
    {A R : Type u} [CommRing A] [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hR : Module.IsMaximalCohenMacaulay R R) (u : A →+* R) (I : Ideal A)
    (hu : I.map u ≤ IsLocalRing.maximalIdeal R)
    (hlt : ringKrullDim (R ⧸ I.map u) < ringKrullDim R) :
    ∃ f ∈ I, ringKrullDim (R ⧸ Ideal.span {u f}) < ringKrullDim R ∧ IsSMulRegular R (u f) ∧
      ∃ _ : IsLocalRing (R ⧸ Ideal.span {u f}),
        Module.IsMaximalCohenMacaulay (R ⧸ Ideal.span {u f}) (R ⧸ Ideal.span {u f}) ∧
          ringKrullDim (R ⧸ Ideal.span {u f}) + 1 = ringKrullDim R := by
  obtain ⟨f, hfI, hf⟩ :=
    hR.exists_mem_notMem_minimalPrimes_of_ringKrullDim_quotient_lt u I hlt
  have hmem : u f ∈ IsLocalRing.maximalIdeal R := hu (Ideal.mem_map_of_mem u hfI)
  obtain ⟨hloc, hcm, hdim⟩ := hR.quotient_span_singleton_of_notMem_minimalPrimes hmem hf
  refine ⟨f, hfI, ?_, hR.isSMulRegular_of_notMem_minimalPrimes hmem hf, hloc, hcm, hdim⟩
  have := hloc
  exact hdim ▸ lt_add_one_of_ne_bot_of_ne_top ringKrullDim_ne_bot ringKrullDim_ne_top

/-- Let `φ : A ⟶ C` be a local homomorphism to a Cohen–Macaulay local ring with `dim(C / 𝔪_A C) <
dim(C)`. Then there is `a ∈ 𝔪_A` such that `φ(a)` is a nonzerodivisor and `dim(C / φ(a)C) + 1 =
dim(C)`. -/
@[stacks 0461 "in the proof: a nonzerodivisor for a local homomorphism"]
theorem IsCohenMacaulayLocalRing.exists_mem_maximalIdeal_isSMulRegular_map_of_ringKrullDim_lt
    (A C : Type u) [CommRing A] [IsLocalRing A] [CommRing C] [IsLocalRing C]
    [IsNoetherianRing C] (hC : IsCohenMacaulayLocalRing C) (φ : A →+* C) (hφ : IsLocalHom φ)
    (hlt : ringKrullDim (C ⧸ Ideal.map φ (IsLocalRing.maximalIdeal A)) < ringKrullDim C) :
    ∃ a ∈ IsLocalRing.maximalIdeal A, IsSMulRegular C (φ a) ∧
      ringKrullDim (C ⧸ Ideal.span {φ a}) + 1 = ringKrullDim C := by
  have := hφ
  obtain ⟨a, ha, -, hreg, hloc, -, hdim⟩ :=
    ((isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay C).mp
      hC).exists_mem_isSMulRegular_map_quotient_isMaximalCohenMacaulay φ
        (IsLocalRing.maximalIdeal A) (IsLocalRing.map_maximalIdeal_le φ) hlt
  exact ⟨a, ha, hreg, hdim⟩
