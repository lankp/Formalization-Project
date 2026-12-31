/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/KrullAkizuki/DominatingDimOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Noetherian local domains of dimension one that dominate a local domain

## Main results

* `exists_localSubring_isNoetherian_ringKrullDim_eq_one`: let `R` be a Noetherian local domain that
  is not a field, with field of fractions `K`. Then there is a Noetherian local ring `R ⊆ R' ⊆ K` of
  dimension one that dominates `R` and is essentially of finite type over `R`.

## Implementation notes

The ring `R'` is a `LocalSubring K`, whose order is domination.

## References

* [Stacks Project, Tag 00P8](https://stacks.math.columbia.edu/tag/00P8)
-/

@[expose] public section

/-- The `R`-algebra structure on a subring `R'` of `K` that contains the image of `R`. The structure
map sends `r : R` to `algebraMap R K r`, which lies in `R'` by the containment hypothesis. This
realizes the inclusion `R → R'`. -/
@[reducible]
noncomputable def algebraOfRange {R : Type*} [CommRing R] {K : Type*} [CommRing K] [Algebra R K]
    (R' : Subring K) (h : (algebraMap R K).range ≤ R') : Algebra R R' :=
  ((algebraMap R K).codRestrict R' (fun r ↦ h ⟨r, rfl⟩)).toAlgebra

/-! ## Auxiliary lemmas -/

/-- The `algebraOfRange` structure on a subalgebra (as a subring) carries the same
finite-type property as the subalgebra's own `R`-algebra structure. -/
lemma finiteType_algebraOfRange (R : Type*) [CommRing R]
    (K : Type*) [CommRing K] [Algebra R K]
    (S₀ : Subalgebra R K) (hRS : (algebraMap R K).range ≤ S₀.toSubring)
    (hft : Algebra.FiniteType R S₀) :
    @Algebra.FiniteType R S₀.toSubring _ _ (algebraOfRange S₀.toSubring hRS) := by
  have he : algebraOfRange S₀.toSubring hRS = S₀.algebra := by
    apply Algebra.algebra_ext; intro r; apply Subtype.ext; rfl
  rwa [he]

/-- A finite-type subalgebra of `K` over a Noetherian `R` is a Noetherian ring (with the
`algebraOfRange` structure). -/
lemma isNoetherianRing_toSubring_of_finiteType (R : Type*) [CommRing R] [IsNoetherianRing R]
    (K : Type*) [CommRing K] [Algebra R K]
    (S₀ : Subalgebra R K) (hRS : (algebraMap R K).range ≤ S₀.toSubring)
    (hft : Algebra.FiniteType R S₀) :
    IsNoetherianRing S₀.toSubring := by
  let : Algebra R S₀.toSubring := algebraOfRange S₀.toSubring hRS
  have : Algebra.FiniteType R S₀.toSubring := finiteType_algebraOfRange R K S₀ hRS hft
  exact Algebra.FiniteType.isNoetherianRing R S₀.toSubring

/-- The range-restriction `R → (algebraMap R K).range` reflects units (it is an isomorphism for a
fraction field). -/
lemma isUnit_of_isUnit_range (R : Type*) [CommRing R]
    (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K]
    (r : R) (huer : IsUnit (⟨algebraMap R K r, ⟨r, rfl⟩⟩ : (algebraMap R K).range)) : IsUnit r := by
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun (IsFractionRing.injective R K))
  have h1 : (⟨algebraMap R K r, ⟨r, rfl⟩⟩ : (algebraMap R K).range) = e r := rfl
  rw [h1] at huer
  simpa using huer.map e.symm

/-- If a valuation subring `V` dominates `R` (via `LocalSubring.range (algebraMap R K) ≤ V`), then
any element of the maximal ideal of `R` has valuation `< 1` in `V`. -/
lemma valuation_lt_one_of_mem_maximalIdeal
    (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (V : ValuationSubring K) (hle : LocalSubring.range (algebraMap R K) ≤ V.toLocalSubring) (r : R)
    (hr : r ∈ IsLocalRing.maximalIdeal R) :
    V.valuation (algebraMap R K r) < 1 := by
  rw [LocalSubring.le_def] at hle
  obtain ⟨hsub, hloc⟩ := hle
  have hmemV : algebraMap R K r ∈ V := hsub ⟨r, rfl⟩
  have hnu : ¬ IsUnit (⟨algebraMap R K r, hmemV⟩ : V) := by
    intro hu
    have huer :
        IsUnit (⟨algebraMap R K r, ⟨r, rfl⟩⟩ : (LocalSubring.range (algebraMap R K)).toSubring) :=
      hloc.map_nonunit _ hu
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hr (isUnit_of_isUnit_range R K r huer))
  exact (ValuationSubring.valuation_lt_one_iff V _).mp hnu

/-- A quotient `a / b` lies in a valuation subring `V` when `v(a) ≤ v(b)`. -/
lemma div_mem_of_valuation_le (K : Type*) [Field K] (V : ValuationSubring K) (a b : K)
    (hb : b ≠ 0)
    (h : V.valuation a ≤ V.valuation b) : a / b ∈ V := by
  apply V.mem_of_valuation_le_one
  rwa [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr (by simpa using hb))]

/-- If a Noetherian subring `S ⊇ R` of `K` lies in a valuation subring dominating `R`, and
`𝔪 S` is contained in the principal ideal `x S` for some nonzero `x ∈ 𝔪`, then `S` has a
height one prime lying over `𝔪`. -/
lemma exists_height_one_prime_comap_eq_maximalIdeal
    (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Subring K) (hRS : (algebraMap R K).range ≤ S) [IsNoetherianRing S]
    (V : ValuationSubring K) (hleV : LocalSubring.range (algebraMap R K) ≤ V.toLocalSubring)
    (hSV : ∀ s ∈ S, s ∈ V)
    (x : R) (hxm : x ∈ IsLocalRing.maximalIdeal R) (hx0 : x ≠ 0)
    (hmx : letI : Algebra R S := algebraOfRange S hRS
      (IsLocalRing.maximalIdeal R).map (algebraMap R S) ≤ Ideal.span {algebraMap R S x}) :
    ∃ q : Ideal S, q.IsPrime ∧ q.height = 1 ∧
      letI : Algebra R S := algebraOfRange S hRS
      q.comap (algebraMap R S) = IsLocalRing.maximalIdeal R := by
  let : Algebra R S := algebraOfRange S hRS
  let fSV : S →+* V :=
    { toFun := fun s ↦ ⟨s.val, hSV s.val s.property⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have : ((IsLocalRing.maximalIdeal V).comap fSV).IsPrime := Ideal.comap_isPrime _ _
  have hxq₀ : algebraMap R S x ∈ (IsLocalRing.maximalIdeal V).comap fSV := by
    rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
    exact valuation_lt_one_of_mem_maximalIdeal R K V hleV x hxm
  obtain ⟨q, hqmin, -⟩ :=
    Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).mpr hxq₀)
  have := hqmin.isPrime
  refine ⟨q, this, le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hqmin) ?_,
    le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.comap_isPrime _ q).ne_top)
      (Ideal.map_le_iff_le_comap.mp (hmx.trans hqmin.le))⟩
  refine Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr fun h ↦ hx0 ?_)
  have hx := (Submodule.eq_bot_iff q).mp (Ideal.height_eq_zero_iff_eq_bot.mp h) _
    (hqmin.le (Ideal.mem_span_singleton_self _))
  exact IsFractionRing.injective R K ((congrArg Subtype.val hx).trans (map_zero _).symm)

/-- The maximal ideal of a Noetherian local domain that is not a field has a finite set `G` of
generators and a nonzero `x ∈ G` of greatest value for a given valuation ring of `K`. -/
private lemma exists_span_eq_maximalIdeal_forall_valuation_le
    (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (hR : ¬ IsField R)
    (V : ValuationSubring K) :
    ∃ G : Finset R, Ideal.span (G : Set R) = IsLocalRing.maximalIdeal R ∧ ∃ x ∈ G, x ≠ 0 ∧
      ∀ g ∈ G, V.valuation (algebraMap R K g) ≤ V.valuation (algebraMap R K x) := by
  have hm : IsLocalRing.maximalIdeal R ≠ ⊥ := by
    rwa [Ne, ← IsLocalRing.isField_iff_maximalIdeal_eq]
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (IsLocalRing.maximalIdeal R)
  have hGne : G.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun hGe ↦ hm (by simp [← hG, hGe])
  obtain ⟨x, hxG, hxmax⟩ :=
    Finset.exists_max_image G (fun g ↦ V.valuation (algebraMap R K g)) hGne
  refine ⟨G, hG, x, hxG, fun hx ↦ hm ?_, hxmax⟩
  rw [← hG, Submodule.span_eq_bot]
  exact fun g hg ↦ by simpa [hx] using hxmax g hg

/-- Let `R` be a Noetherian local domain that is not a field, with field of fractions `K`. Then
there are a ring `R ⊆ S ⊆ K` essentially of finite type over `R` and a prime `q` of `S` of height
one that lies over the maximal ideal of `R`. -/
lemma exists_subring_finiteType_height_one_prime
    (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (hR : ¬ IsField R) :
    ∃ (S : Subring K) (hRS : (algebraMap R K).range ≤ S) (q : Ideal S) (_ : q.IsPrime),
      letI : Algebra R S := algebraOfRange S hRS
      Algebra.FiniteType R S ∧
      q.height = 1 ∧
      q.comap (algebraMap R S) = IsLocalRing.maximalIdeal R := by
  obtain ⟨V, hleV⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.range (algebraMap R K))
  obtain ⟨G, hG, x, hxG, hx0, hxmax⟩ := exists_span_eq_maximalIdeal_forall_valuation_le R K hR V
  have hxK0 : algebraMap R K x ≠ 0 := by simpa using (IsFractionRing.injective R K).ne hx0
  -- the blowup algebra `R[g / x : g ∈ G]`
  let S₀ : Subalgebra R K :=
    Algebra.adjoin R ((fun g ↦ algebraMap R K g / algebraMap R K x) '' (G : Set R))
  let S : Subring K := S₀.toSubring
  have hRS : (algebraMap R K).range ≤ S := fun _ ⟨r, hr⟩ ↦ hr ▸ S₀.algebraMap_mem r
  have hSV : ∀ s ∈ S, s ∈ V := fun s hs ↦ Algebra.adjoin_induction
    (by rintro _ ⟨g, hg, rfl⟩; exact div_mem_of_valuation_le K V _ _ hxK0 (hxmax g hg))
    (fun r ↦ (LocalSubring.le_def.mp hleV).1 ⟨r, rfl⟩) (fun _ _ _ _ ↦ add_mem)
    (fun _ _ _ _ ↦ mul_mem) hs
  have hFT0 : Algebra.FiniteType R S₀ :=
    S₀.fg_iff_finiteType.1 (Subalgebra.fg_def.2 ⟨_, G.finite_toSet.image _, rfl⟩)
  let : Algebra R S := algebraOfRange S hRS
  have : IsNoetherianRing S := isNoetherianRing_toSubring_of_finiteType R K S₀ hRS hFT0
  have hmx : (IsLocalRing.maximalIdeal R).map (algebraMap R S) ≤
      Ideal.span {algebraMap R S x} := by
    rw [← hG, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton']
    refine ⟨⟨algebraMap R K g / algebraMap R K x, Algebra.subset_adjoin ⟨g, hg, rfl⟩⟩,
      Subtype.ext ?_⟩
    exact div_mul_cancel₀ _ hxK0
  obtain ⟨q, hq, hht, hcomap⟩ :=
    exists_height_one_prime_comap_eq_maximalIdeal R K S hRS V hleV hSV x
      (hG ▸ Ideal.subset_span hxG) hx0 hmx
  exact ⟨S, hRS, q, hq, finiteType_algebraOfRange R K S₀ hRS hFT0, hht, hcomap⟩

/-- If the prime `q` of `S` lies over the maximal ideal of `R`, then the localization `S_q`
dominates `R`. -/
lemma range_le_ofPrime_of_comap_eq_maximalIdeal
    (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Subring K) (hRS : (algebraMap R K).range ≤ S) (q : Ideal S) [q.IsPrime]
    (hq : letI : Algebra R S := algebraOfRange S hRS
          q.comap (algebraMap R S) = IsLocalRing.maximalIdeal R) :
    LocalSubring.range (algebraMap R K) ≤ LocalSubring.ofPrime S q := by
  let instS : Algebra R S := algebraOfRange S hRS
  have hincl : (LocalSubring.range (algebraMap R K)).toSubring ≤
      (LocalSubring.ofPrime S q).toSubring := le_trans hRS (LocalSubring.le_ofPrime S q)
  set Sq := (LocalSubring.ofPrime S q).toSubring
  let instSq : Algebra R Sq := algebraOfRange Sq hincl
  have : IsScalarTower R S Sq := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalization.AtPrime Sq q := inferInstance
  -- The contraction of the maximal ideal of `S_q` to `R` is `𝔪`:
  -- it contracts to `q` in `S` (localization at a prime), and `q ∩ R = 𝔪` (hq).
  have hcomapSq : Ideal.comap (algebraMap R Sq) (IsLocalRing.maximalIdeal Sq)
      = IsLocalRing.maximalIdeal R := by
    have h := Ideal.under_under (A := R) (B := S) (C := Sq) (IsLocalRing.maximalIdeal Sq)
    rw [IsLocalization.AtPrime.under_maximalIdeal Sq q] at h
    change Ideal.under R (IsLocalRing.maximalIdeal Sq) = _
    rwa [← h]
  -- Hence `R → S_q` is a local ring homomorphism.
  have hlocalg : IsLocalHom (algebraMap R Sq) :=
    ((IsLocalRing.local_hom_TFAE (algebraMap R Sq)).out 4 1).mp hcomapSq.ge
  -- Unfold the domination relation: an inclusion of subrings plus locality.
  rw [LocalSubring.le_def]
  refine ⟨hincl, ⟨fun x hx ↦ ?_⟩⟩
  obtain ⟨_, r, rfl⟩ := x
  exact (hlocalg.map_nonunit r hx).map (algebraMap R K).rangeRestrict

/-! ## Main statement -/

/-- Let `R` be a Noetherian local domain that is not a field, with field of fractions `K`. Then
there is a local ring `R ⊆ R' ⊆ K` such that:

1. `R'` dominates `R`;
2. `R'` is Noetherian;
3. `R'` has dimension one;
4. `R'` is essentially of finite type over `R`. -/
@[stacks 00P8]
theorem exists_localSubring_isNoetherian_ringKrullDim_eq_one
    (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (hR : ¬ IsField R) :
    ∃ (R' : LocalSubring K) (hle : LocalSubring.range (algebraMap R K) ≤ R'),
      IsNoetherianRing R'.toSubring ∧
      ringKrullDim R'.toSubring = 1 ∧
      letI : Algebra R R'.toSubring :=
        algebraOfRange R'.toSubring (LocalSubring.le_def.mp hle).choose
      Algebra.EssFiniteType R R'.toSubring := by
  -- Get the blow-up subring `S` and the height-1 prime `q` lying over `𝔪`.
  obtain ⟨S, hRS, q, hqp, hFT, hht, hcomap⟩ := exists_subring_finiteType_height_one_prime R K hR
  let : Algebra R S := algebraOfRange S hRS
  let : Algebra R (LocalSubring.ofPrime S q).toSubring :=
    algebraOfRange (LocalSubring.ofPrime S q).toSubring
      (le_trans hRS (LocalSubring.le_ofPrime S q))
  have : Algebra.EssFiniteType R S := Algebra.EssFiniteType.of_finiteType R S
  have : Algebra.EssFiniteType S (LocalSubring.ofPrime S q).toSubring :=
    Algebra.EssFiniteType.of_isLocalization (LocalSubring.ofPrime S q).toSubring q.primeCompl
  have : IsScalarTower R S (LocalSubring.ofPrime S q).toSubring :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hEFT : Algebra.EssFiniteType R (LocalSubring.ofPrime S q).toSubring :=
    Algebra.EssFiniteType.comp R S (LocalSubring.ofPrime S q).toSubring
  refine ⟨LocalSubring.ofPrime S q, range_le_ofPrime_of_comap_eq_maximalIdeal R K S hRS q hcomap,
    Algebra.EssFiniteType.isNoetherianRing R _, ?_, hEFT⟩
  simp [IsLocalization.AtPrime.ringKrullDim_eq_height q (LocalSubring.ofPrime S q).toSubring, hht]
