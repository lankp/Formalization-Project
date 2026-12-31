/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/MonogenicN1.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.MinimalPrimes
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.NagataDomain
public import Preliminaries.CommutativeAlgebra.Nagata.N1
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Monogenic extensions of a normal domain

Let `A` be a normal Noetherian domain with field of fractions `K`, and `C ⊆ K` generated
over `A` by one element `y`.

## Main results

* `MonogenicN1.isN1_of_forall_isN1_atPrime`: a localization of `C` is N-1 if its local rings are.
* `MonogenicN1.surjective_and_ker_quotient_span_singleton`: `C ⧸ (y)` is the quotient of `A` by the
  ideal of the denominators.
* `MonogenicN1.isN1_atPrime_of_mem`: if `A` is a Nagata ring, then the local ring of `C` at a prime
  that contains `y`, and over which `A` is local, is N-1.

## References

* [Stacks Project, Tag 0330](https://stacks.math.columbia.edu/tag/0330)
* [Stacks Project, Tag 0331](https://stacks.math.columbia.edu/tag/0331)
* [Stacks Project, Tag 031T](https://stacks.math.columbia.edu/tag/031T)
* [Stacks Project, Tag 032Y](https://stacks.math.columbia.edu/tag/032Y)
* [Stacks Project, Tag 0333](https://stacks.math.columbia.edu/tag/0333)
-/

@[expose] public section

namespace MonogenicN1

universe u v

open Polynomial IsLocalRing

/-! ### Generalities on N-1 -/

/-- A Noetherian normal domain is N-1: its integral closure is itself. -/
theorem isN1_of_isIntegrallyClosed (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] : IsN1 R := by
  change Module.Finite R (integralClosure R (FractionRing R))
  rw [IsIntegrallyClosed.integralClosure_eq_bot (R := R) (FractionRing R)]
  exact Module.Finite.equiv
    (Algebra.botEquivOfInjective
      (IsFractionRing.injective R (FractionRing R))).symm.toLinearEquiv

/-- N-1 is invariant under a ring isomorphism. -/
theorem isN1_of_ringEquiv {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (e : R ≃+* S) (h : IsN1 R) : IsN1 S := by
  let : Algebra R S := e.toRingHom.toAlgebra
  have halg : ∀ r : R, algebraMap R S r = e r := fun _ ↦ rfl
  have : IsLocalization (⊥ : Submonoid R) S := by
    rw [isLocalization_iff]
    refine ⟨fun y ↦ ?_, fun z ↦ ⟨⟨e.symm z, 1⟩, ?_⟩, fun {x y} hxy ↦ ⟨1, ?_⟩⟩
    · rw [show (y : R) = 1 from Submonoid.mem_bot.1 y.2, map_one]
      exact isUnit_one
    · simp [halg]
    · have hxy' : x = y := e.injective (by rw [← halg x, ← halg y]; exact hxy)
      rw [hxy']
  exact (isN1_and_isJapaneseRing_of_isLocalization (⊥ : Submonoid R) S).1 h

/-- The Nagata condition is invariant under isomorphisms of rings, also between different
universes. -/
theorem isNagataRing_of_ringEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (hR : IsNagataRing R) : IsNagataRing S := by
  have : IsNoetherianRing R := hR.1
  refine ⟨isNoetherianRing_of_ringEquiv R e, fun q hq ↦ ?_⟩
  have : (q.comap (e : R →+* S)).IsPrime := Ideal.comap_isPrime (e : R →+* S) q
  exact IsJapaneseRing.of_ringEquiv
    (Ideal.quotientEquiv _ q e
      (Ideal.map_comap_of_surjective (e : R →+* S) e.surjective q).symm)
    (hR.2 _)

/-- A quotient of a Nagata ring is Nagata. -/
theorem isNagataRing_quotient {R : Type u} [CommRing R] (hR : IsNagataRing R) (I : Ideal R) :
    IsNagataRing (R ⧸ I) := by
  have : IsNoetherianRing R := hR.1
  refine ⟨inferInstance, fun q hq ↦ ?_⟩
  have : (q.comap (Ideal.Quotient.mk I)).IsPrime := Ideal.comap_isPrime _ q
  have hsurj : Function.Surjective (Ideal.quotientMap q (Ideal.Quotient.mk I) le_rfl) := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk _ w, Ideal.quotientMap_mk⟩
  exact IsJapaneseRing.of_ringEquiv
    (RingEquiv.ofBijective _ ⟨Ideal.quotientMap_injective, hsurj⟩) (hR.2 _)

/-- If some localization of `C` at a prime `𝔮` is N-1, then so is `Localization.AtPrime 𝔮`. -/
theorem isN1_atPrime_of_isLocalization {C T : Type u} [CommRing C] [IsDomain C] [CommRing T]
    [IsDomain T] [Algebra C T] (𝔮 : Ideal C) [𝔮.IsPrime] [IsLocalization 𝔮.primeCompl T]
    (h : IsN1 T) : IsN1 (Localization.AtPrime 𝔮) := by
  have : IsDomain (Localization.AtPrime 𝔮) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔮.primeCompl_le_nonZeroDivisors
  exact isN1_of_ringEquiv
    (IsLocalization.algEquiv 𝔮.primeCompl T (Localization.AtPrime 𝔮)).toRingEquiv h

/-- A ring between a domain and its fraction field has that field as its fraction field. -/
theorem isFractionRing_of_injective {A C K : Type u} [CommRing A] [IsDomain A] [CommRing C]
    [Field K] [Algebra A C] [Algebra C K] [Algebra A K] [IsScalarTower A C K] [IsFractionRing A K]
    (hinj : Function.Injective (algebraMap C K)) : IsFractionRing C K := by
  have : IsDomain C := Function.Injective.isDomain (algebraMap C K) hinj
  refine (isLocalization_iff (M := nonZeroDivisors C) (S := K)).2
    ⟨fun y ↦ isUnit_iff_ne_zero.2 fun hy ↦ nonZeroDivisors.ne_zero y.2
      (hinj (by rw [hy, map_zero])), fun z ↦ ?_, fun {x y} hxy ↦ ⟨1, by rw [hinj hxy]⟩⟩
  obtain ⟨a, b, hb, hz⟩ := IsFractionRing.div_surjective (A := A) (K := K) z
  have hbK : algebraMap A K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hbC : algebraMap A C b ∈ nonZeroDivisors C := by
    refine mem_nonZeroDivisors_of_ne_zero fun hc ↦ hbK ?_
    rw [IsScalarTower.algebraMap_apply A C K, hc, map_zero]
  refine ⟨⟨algebraMap A C a, ⟨algebraMap A C b, hbC⟩⟩, ?_⟩
  change z * algebraMap C K (algebraMap A C b) = algebraMap C K (algebraMap A C a)
  rw [← IsScalarTower.algebraMap_apply A C K, ← IsScalarTower.algebraMap_apply A C K, ← hz,
    div_mul_cancel₀ _ hbK]

/-- An algebra generated by one element is of finite type. -/
theorem finiteType_of_adjoin_singleton {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]
    (y : C) (hgen : Algebra.adjoin A ({y} : Set C) = ⊤) : Algebra.FiniteType A C :=
  ⟨⟨{y}, by simpa using hgen⟩⟩

/-- An algebra generated by one element over a Noetherian ring is Noetherian. -/
theorem isNoetherianRing_of_adjoin_singleton {A C : Type u} [CommRing A] [IsNoetherianRing A]
    [CommRing C] [Algebra A C] (y : C) (hgen : Algebra.adjoin A ({y} : Set C) = ⊤) :
    IsNoetherianRing C :=
  have := finiteType_of_adjoin_singleton y hgen
  Algebra.FiniteType.isNoetherianRing A C

/-- If `A → C → K` is the inclusion of `A` in a field of fractions, then `A → C` is injective. -/
theorem injective_algebraMap_of_isFractionRing {A C K : Type u} [CommRing A] [CommRing C]
    [Field K] [Algebra A C] [Algebra C K] [Algebra A K] [IsScalarTower A C K]
    [IsFractionRing A K] : Function.Injective (algebraMap A C) := fun a b hab ↦
  IsFractionRing.injective A K (by
    rw [IsScalarTower.algebraMap_apply A C K, IsScalarTower.algebraMap_apply A C K, hab])

/-! ### Clearing denominators in a monogenic algebra -/

/-- If `a y = b` with `a b : A` and `C` is generated over `A` by `y`, then every element of `C`
becomes an element of `A` after multiplication by a power of `a`. -/
theorem exists_pow_mul_eq_algebraMap {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]
    (y : C) (hgen : Algebra.adjoin A ({y} : Set C) = ⊤) (a b : A)
    (hab : algebraMap A C a * y = algebraMap A C b) (c : C) :
    ∃ (n : ℕ) (α : A), algebraMap A C a ^ n * c = algebraMap A C α := by
  have hc : c ∈ Algebra.adjoin A ({y} : Set C) := by rw [hgen]; exact Algebra.mem_top
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨1, b, by rwa [pow_one]⟩
  | algebraMap r => exact ⟨0, r, by rw [pow_zero, one_mul]⟩
  | add c₁ c₂ _ _ ih₁ ih₂ =>
    obtain ⟨n₁, α₁, e₁⟩ := ih₁
    obtain ⟨n₂, α₂, e₂⟩ := ih₂
    have k₁ : max n₁ n₂ - n₁ + n₁ = max n₁ n₂ := Nat.sub_add_cancel (le_max_left _ _)
    have k₂ : max n₁ n₂ - n₂ + n₂ = max n₁ n₂ := Nat.sub_add_cancel (le_max_right _ _)
    refine ⟨max n₁ n₂, a ^ (max n₁ n₂ - n₁) * α₁ + a ^ (max n₁ n₂ - n₂) * α₂, ?_⟩
    calc algebraMap A C a ^ max n₁ n₂ * (c₁ + c₂)
        = algebraMap A C a ^ (max n₁ n₂ - n₁ + n₁) * c₁
            + algebraMap A C a ^ (max n₁ n₂ - n₂ + n₂) * c₂ := by
          rw [k₁, k₂, mul_add]
      _ = algebraMap A C a ^ (max n₁ n₂ - n₁) * (algebraMap A C a ^ n₁ * c₁)
            + algebraMap A C a ^ (max n₁ n₂ - n₂) * (algebraMap A C a ^ n₂ * c₂) := by
          rw [pow_add, pow_add, mul_assoc, mul_assoc]
      _ = algebraMap A C (a ^ (max n₁ n₂ - n₁) * α₁ + a ^ (max n₁ n₂ - n₂) * α₂) := by
          rw [e₁, e₂, map_add, map_mul, map_mul, map_pow, map_pow]
  | mul c₁ c₂ _ _ ih₁ ih₂ =>
    obtain ⟨n₁, α₁, e₁⟩ := ih₁
    obtain ⟨n₂, α₂, e₂⟩ := ih₂
    refine ⟨n₁ + n₂, α₁ * α₂, ?_⟩
    calc algebraMap A C a ^ (n₁ + n₂) * (c₁ * c₂)
        = (algebraMap A C a ^ n₁ * c₁) * (algebraMap A C a ^ n₂ * c₂) := by ring
      _ = algebraMap A C (α₁ * α₂) := by rw [e₁, e₂, map_mul]

/-- The generator of a monogenic subring of the fraction field is a fraction. -/
theorem exists_mul_eq_of_isFractionRing {A C K : Type u} [CommRing A] [IsDomain A] [CommRing C]
    [Field K] [Algebra A C] [Algebra C K] [Algebra A K] [IsScalarTower A C K]
    [IsFractionRing A K] (hinj : Function.Injective (algebraMap C K)) (y : C) :
    ∃ a b : A, a ≠ 0 ∧ algebraMap A C a * y = algebraMap A C b := by
  obtain ⟨b, a, ha, hab⟩ := IsFractionRing.div_surjective (A := A) (K := K) (algebraMap C K y)
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have hane : algebraMap A K a ≠ 0 := by simp [ha0]
  have key : algebraMap A K a * algebraMap C K y = algebraMap A K b := by
    rw [← hab]
    field_simp
  refine ⟨a, b, ha0, hinj ?_⟩
  rwa [map_mul, ← IsScalarTower.algebraMap_apply A C K, ← IsScalarTower.algebraMap_apply A C K]

/-! ### The kernel of the evaluation homomorphism `A[X] → A[y]` -/

private theorem leadingCoeff_mul_X_sub_C {A : Type u} [CommRing A] [IsDomain A] (f : A[X]) (a : A)
    (g : A[X]) (hg : g = f * X - C a) (hfx : (f * X).natDegree = f.natDegree + 1) :
    g.leadingCoeff = f.leadingCoeff := by
  have hdeg : (-(C a) : A[X]).degree < (f * X).degree := by
    rw [degree_neg]
    exact lt_of_le_of_lt degree_C_le
      (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [hfx]; lia))
  have hadd := Polynomial.leadingCoeff_add_of_degree_lt hdeg
  rw [hg, sub_eq_neg_add, hadd, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X,
    mul_one]

private theorem aeval_eraseLead_add_C_mul_X_pow {A K : Type u} [CommRing A] [Field K]
    [Algebra A K] {y : K} (f : A[X]) (b : A) (hb : (algebraMap A K) b = f.leadingCoeff • y)
    (hd : f.natDegree ≠ 0) :
    aeval y (f.eraseLead + C b * X ^ (f.natDegree - 1)) = aeval y f := by
  have hsplit : f.eraseLead + C f.leadingCoeff * X ^ f.natDegree = f :=
    Polynomial.eraseLead_add_C_mul_X_pow f
  have h1 : aeval y f = aeval y f.eraseLead + algebraMap A K f.leadingCoeff * y ^ f.natDegree := by
    simpa only [map_add, map_mul, aeval_C, map_pow, aeval_X] using (congrArg (aeval y) hsplit).symm
  have h2 : algebraMap A K b = algebraMap A K f.leadingCoeff * y := by
    rw [hb, Algebra.smul_def]
  have hdpos : f.natDegree - 1 + 1 = f.natDegree := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hd)
  simp only [map_add, map_mul, aeval_C, map_pow, aeval_X, h2, h1]
  rw [mul_assoc, ← pow_succ', hdpos]

private theorem aeval_mem_bot_of_mul_aeval_mem_bot {A K : Type u}
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
    {y : K} :
    ∀ (n : ℕ) (f : A[X]), f.natDegree ≤ n → y * aeval y f ∈ (⊥ : Subalgebra A K) →
      aeval y f ∈ (⊥ : Subalgebra A K) := by
  intro n
  induction n with
  | zero =>
    intro f hf _
    rw [Polynomial.eq_C_of_natDegree_le_zero hf]
    simp
  | succ n ih =>
    intro f hf h
    by_cases hd : f.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_le_zero hd.le]
      simp
    obtain ⟨a, ha⟩ := Algebra.mem_bot.1 h
    -- `g = f X - a` vanishes at `y` and has the same leading coefficient as `f`.
    set g : A[X] := f * X - C a with hg
    have hgy : aeval y g = 0 := by
      rw [hg, map_sub, map_mul, aeval_X, aeval_C, ha, mul_comm, sub_self]
    have hlc : g.leadingCoeff = f.leadingCoeff :=
      leadingCoeff_mul_X_sub_C f a g hg (natDegree_mul_X fun h0 ↦ hd (by simp [h0]))
    have hint : IsIntegral A (f.leadingCoeff • y) := by
      rw [← hlc]; exact isIntegral_leadingCoeff_smul _ _ hgy
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    -- Replacing the top term `a_d y ^ d` of `f` by `b y ^ (d - 1)` lowers the degree.
    set d := f.natDegree with hdd
    set f' : A[X] := f.eraseLead + C b * X ^ (d - 1) with hf'
    have hev : aeval y f' = aeval y f := aeval_eraseLead_add_C_mul_X_pow f b hb hd
    have hdeg' : f'.natDegree ≤ n := (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.eraseLead_natDegree_le f).trans (by lia))
        ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by lia)))
    rw [← hev]
    exact ih f' hdeg' (by rwa [hev])

/-- Let `A` be a domain, integrally closed in its field of fractions `K`, let `y ∈ K` and
`z ∈ A[y]`. If `y * z` lies in `A`, then so does `z`. -/
theorem mem_bot_of_mul_mem_bot_of_mem_adjoin_singleton {A K : Type u} [CommRing A]
    [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] {y z : K}
    (hz : z ∈ Algebra.adjoin A ({y} : Set K)) (h : y * z ∈ (⊥ : Subalgebra A K)) :
    z ∈ (⊥ : Subalgebra A K) := by
  have aux : ∀ (n : ℕ) (f : A[X]), f.natDegree ≤ n →
      y * aeval y f ∈ (⊥ : Subalgebra A K) → aeval y f ∈ (⊥ : Subalgebra A K) :=
    aeval_mem_bot_of_mul_aeval_mem_bot
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨f, rfl⟩ := hz
  exact aux f.natDegree f le_rfl h

private theorem algebraMap_mem_adjoin_singleton {A B K : Type u} [CommRing A] [CommRing B]
    [Field K] [Algebra A B] [Algebra A K] [Algebra B K] [IsScalarTower A B K] (y₀ : B)
    (htop : Algebra.adjoin A ({y₀} : Set B) = ⊤) (b : B) :
    algebraMap B K b ∈ Algebra.adjoin A ({algebraMap B K y₀} : Set K) := by
  have hmap : (Algebra.adjoin A ({y₀} : Set B)).map (IsScalarTower.toAlgHom A B K)
      = Algebra.adjoin A ({algebraMap B K y₀} : Set K) := by
    rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
  rw [htop] at hmap
  rw [← hmap]
  exact ⟨b, Algebra.mem_top, rfl⟩

private theorem ker_quotient_span_singleton_comp_algebraMap {A B K : Type u}
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [Field K] [Algebra A B]
    [Algebra A K] [Algebra B K] [IsScalarTower A B K] [IsFractionRing A K]
    (hinj : Function.Injective (algebraMap B K)) (y₀ : B)
    (hrange : ∀ b : B, algebraMap B K b ∈ Algebra.adjoin A ({algebraMap B K y₀} : Set K)) :
    RingHom.ker ((Ideal.Quotient.mk (Ideal.span {y₀})).comp (algebraMap A B)) =
      Submodule.comap (Algebra.linearMap A K) (A ∙ algebraMap B K y₀) := by
  have htower (a : A) := IsScalarTower.algebraMap_apply A B K a
  ext a
  simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, Submodule.mem_comap, Algebra.linearMap_apply,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have hzK : algebraMap A K a = algebraMap B K y₀ * algebraMap B K c := by
      rw [htower, hc, map_mul]
    have hmem : algebraMap B K c ∈ (⊥ : Subalgebra A K) := by
      refine mem_bot_of_mul_mem_bot_of_mem_adjoin_singleton (hrange c) ?_
      rw [← hzK]
      exact ⟨a, rfl⟩
    obtain ⟨a', ha'⟩ := Algebra.mem_bot.1 hmem
    exact ⟨a', by rw [Algebra.smul_def, ha', hzK]; ring⟩
  · rintro ⟨a', ha'⟩
    refine ⟨algebraMap A B a', hinj ?_⟩
    rw [map_mul, ← htower a, ← ha', Algebra.smul_def, ← htower a']
    ring

/-- Let `A` be a domain, integrally closed in its field of fractions `K`, and let `B ⊆ K` be
generated over `A` by `y₀`. Then `A → B ⧸ y₀B` is surjective, with kernel `A ∩ y₀A`. -/
theorem surjective_and_ker_quotient_span_singleton {A B K : Type u} [CommRing A]
    [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] [IsFractionRing A K]
    (hinj : Function.Injective (algebraMap B K)) (y₀ : B)
    (htop : Algebra.adjoin A ({y₀} : Set B) = ⊤) :
    Function.Surjective ((Ideal.Quotient.mk (Ideal.span {y₀})).comp (algebraMap A B)) ∧
      RingHom.ker ((Ideal.Quotient.mk (Ideal.span {y₀})).comp (algebraMap A B))
        = (Submodule.span A {algebraMap B K y₀}).comap (Algebra.linearMap A K) := by
  -- The image of `B` in `K` is `A[y]`.
  have hrange : ∀ b : B, algebraMap B K b ∈ Algebra.adjoin A ({algebraMap B K y₀} : Set K) :=
    algebraMap_mem_adjoin_singleton y₀ htop
  refine ⟨?_, ?_⟩
  · -- Modulo `y₀`, an element of `B = A[y₀]` is its own constant term.
    intro c
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hb : b ∈ Algebra.adjoin A ({y₀} : Set B) := by rw [htop]; exact Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
    obtain ⟨f, rfl⟩ := hb
    obtain ⟨g, hg⟩ : (Polynomial.X : Polynomial A) ∣ f - Polynomial.C (f.coeff 0) := by
      rw [Polynomial.X_dvd_iff]; simp
    have heq : Polynomial.aeval y₀ f
        = algebraMap A B (f.coeff 0) + y₀ * Polynomial.aeval y₀ g := by
      have hcong := congrArg (Polynomial.aeval y₀) hg
      simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hcong
      linear_combination hcong
    refine ⟨f.coeff 0, ?_⟩
    change Ideal.Quotient.mk (Ideal.span {y₀}) (algebraMap A B (f.coeff 0))
      = Ideal.Quotient.mk _ (Polynomial.aeval y₀ f)
    rw [heq, map_add, Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_span_singleton.2 ⟨Polynomial.aeval y₀ g, rfl⟩), add_zero]
  · exact ker_quotient_span_singleton_comp_algebraMap hinj y₀ hrange

/-! ### Localizations of a monogenic algebra -/

private theorem algebraMap_algebraMap_ne_zero {A C D : Type u} [CommRing A] [CommRing C]
    [CommRing D] [Algebra A C] [Algebra C D] (hAC : Function.Injective (algebraMap A C))
    (hCD : Function.Injective (algebraMap C D)) (a : A) (ha0 : a ≠ 0) (g : D)
    (hgdef : g = (algebraMap C D) ((algebraMap A C) a)) : g ≠ 0 := by
  intro hh
  refine ha0 (hAC (hCD ?_))
  rw [map_zero, map_zero, ← hgdef]
  exact hh

private theorem le_nonZeroDivisors_of_isUnit_algebraMap {A : Type u} [CommRing A] [IsDomain A]
    (E : Type u) [CommRing E] [IsDomain E] [Algebra A E] (N : Submonoid A)
    (hmemN : ∀ (x : A), x ∈ N ↔ IsUnit ((algebraMap A E) x)) : N ≤ nonZeroDivisors A := by
  intro x hx
  refine mem_nonZeroDivisors_of_ne_zero fun hx0 ↦ ?_
  rw [hmemN, hx0, map_zero] at hx
  exact not_isUnit_zero hx

private theorem exists_mul_algebraMap_eq_of_adjoin_singleton {A C D : Type u} [CommRing A]
    [CommRing C] [CommRing D] [Algebra A C] [Algebra C D] (M : Submonoid C) [IsLocalization M D]
    (y : C) (hgen : Algebra.adjoin A ({y} : Set C) = ⊤) (a : A) (b : A)
    (hab : (algebraMap A C) a * y = (algebraMap A C) b) (g : D) (E : Type u) [CommRing E]
    [Algebra D E] [IsLocalization (Submonoid.powers g) E] [Algebra A E] (F : C →+* E)
    (hF : ∀ (x : C), F x = (algebraMap D E) ((algebraMap C D) x))
    (hAF : ∀ x : A, algebraMap A E x = F (algebraMap A C x))
    (hga : algebraMap D E g = algebraMap A E a) (hau : IsUnit (algebraMap A E a))
    (N : Submonoid A) (hmemN : ∀ (x : A), x ∈ N ↔ IsUnit ((algebraMap A E) x)) :
    ∀ (z : E), ∃ (x : A × ↥N), z * (algebraMap A E) ↑x.2 = (algebraMap A E) x.1 := by
  intro z
  -- Write `z = d / gⁿ`, `d = c / m`, `c = α / a ^ k` and `m = α' / a ^ k'`.
  obtain ⟨⟨d, gn⟩, hz⟩ := IsLocalization.surj (M := Submonoid.powers g) z
  obtain ⟨n, hn⟩ := gn.2
  have hn : g ^ n = (gn : D) := hn
  obtain ⟨⟨c, m⟩, hd⟩ := IsLocalization.surj (M := M) d
  obtain ⟨k, α, hk⟩ := exists_pow_mul_eq_algebraMap y hgen a b hab c
  obtain ⟨k', α', hk'⟩ := exists_pow_mul_eq_algebraMap y hgen a b hab (m : C)
  have hz' : z * algebraMap A E a ^ n = algebraMap D E d := by
    rw [← hga, ← map_pow, hn]
    exact hz
  have hd' : algebraMap D E d * F (m : C) = F c := by simp only [hF, ← map_mul, hd]
  have hk2 : algebraMap A E a ^ k * F c = algebraMap A E α := by
    rw [hAF a, hAF α, ← map_pow, ← map_mul, hk]
  have hk2' : algebraMap A E a ^ k' * F (m : C) = algebraMap A E α' := by
    rw [hAF a, hAF α', ← map_pow, ← map_mul, hk']
  have hmu : IsUnit (F (m : C)) := by
    rw [hF]
    exact (IsLocalization.map_units D m).map (algebraMap D E)
  have hα'u : IsUnit (algebraMap A E α') := by
    rw [← hk2']
    exact (hau.pow k').mul hmu
  refine ⟨⟨α * a ^ k', ⟨α' * a ^ (n + k), ?_⟩⟩, ?_⟩
  · rw [hmemN, map_mul, map_pow]
    exact hα'u.mul (hau.pow (n + k))
  · change z * algebraMap A E (α' * a ^ (n + k)) = algebraMap A E (α * a ^ k')
    simp only [map_mul, map_pow]
    linear_combination (-(z * algebraMap A E a ^ (n + k))) * hk2' +
      (algebraMap A E a ^ k * algebraMap A E a ^ k' * F (m : C)) * hz' +
      (algebraMap A E a ^ (k + k')) * hd' + (algebraMap A E a ^ k') * hk2

/-- Let `D` be a localization of `C = A[y]` and `a ≠ 0` an element of `A` with `a y ∈ A`. Then
`D[1/a]` is a localization of `A`, hence normal. -/
private theorem isIntegrallyClosed_of_isLocalization_powers {A C D E : Type u} [CommRing A]
    [IsDomain A] [IsIntegrallyClosed A] [CommRing C] [CommRing D] [IsDomain D] [CommRing E]
    [Algebra A C] [Algebra C D] [Algebra D E] (M : Submonoid C) [IsLocalization M D]
    (hAC : Function.Injective (algebraMap A C)) (hCD : Function.Injective (algebraMap C D))
    {y : C} (hgen : Algebra.adjoin A ({y} : Set C) = ⊤) {a b : A}
    (hab : algebraMap A C a * y = algebraMap A C b) {g : D}
    (hg : g = algebraMap C D (algebraMap A C a)) (hg0 : g ≠ 0)
    [IsLocalization (Submonoid.powers g) E] : IsIntegrallyClosed E := by
  have hpow : Submonoid.powers g ≤ nonZeroDivisors D :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hg0
  have : IsDomain E := IsLocalization.isDomain_of_le_nonZeroDivisors E hpow
  let F : C →+* E := (algebraMap D E).comp (algebraMap C D)
  let : Algebra A E := (F.comp (algebraMap A C)).toAlgebra
  have hAE : Function.Injective (algebraMap A E) :=
    (IsLocalization.injective E hpow).comp (hCD.comp hAC)
  have hga : algebraMap D E g = algebraMap A E a := congrArg (algebraMap D E) hg
  have hau : IsUnit (algebraMap A E a) :=
    hga ▸ IsLocalization.map_units E ⟨g, Submonoid.mem_powers g⟩
  -- the elements of `A` that become invertible in `E`
  let N : Submonoid A := (IsUnit.submonoid E).comap (algebraMap A E)
  have hN (x : A) : x ∈ N ↔ IsUnit (algebraMap A E x) := Iff.rfl
  have : IsLocalization N E := by
    rw [isLocalization_iff]
    exact ⟨fun w ↦ w.2, exists_mul_algebraMap_eq_of_adjoin_singleton M y hgen a b hab g E F
      (fun _ ↦ rfl) (fun _ ↦ rfl) hga hau N hN, fun {x z} hxz ↦ ⟨1, by rw [hAE hxz]⟩⟩
  exact isIntegrallyClosed_of_isLocalization E N (le_nonZeroDivisors_of_isUnit_algebraMap E N hN)

/-- Let `D` be a localization of `C = A[y]`. If the localizations of `D` at its maximal ideals are
N-1, then so is `D`. -/
theorem isN1_of_forall_isN1_atPrime {A C D K : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing C] [IsDomain C] [CommRing D] [IsDomain D]
    [Field K] [Algebra A C] [Algebra C K] [Algebra A K] [IsScalarTower A C K] [IsFractionRing A K]
    [Algebra C D] [Algebra D K] [IsScalarTower C D K] [IsNoetherianRing D]
    (M : Submonoid C) [IsLocalization M D] (hM : M ≤ nonZeroDivisors C)
    (hinj : Function.Injective (algebraMap C K))
    (y : C) (hgen : Algebra.adjoin A ({y} : Set C) = ⊤)
    (h : ∀ (𝔪 : Ideal D) (_ : 𝔪.IsMaximal), IsN1 (Localization.AtPrime 𝔪)) :
    IsN1 D := by
  have hAC : Function.Injective (algebraMap A C) :=
    injective_algebraMap_of_isFractionRing (K := K)
  have hCD : Function.Injective (algebraMap C D) := IsLocalization.injective D hM
  obtain ⟨a, b, ha0, hab⟩ := exists_mul_eq_of_isFractionRing (A := A) hinj y
  have hg0 := algebraMap_algebraMap_ne_zero hAC hCD a ha0 _ rfl
  exact (isN1_iff_exists_isIntegrallyClosed_away_and_forall_isN1_atPrime D).mpr
    ⟨⟨_, hg0, isIntegrallyClosed_of_isLocalization_powers M hAC hCD hgen hab rfl hg0⟩, h⟩

/-! ### The local case -/

private theorem exists_eq_algebraMap_add_mul {A C : Type u} [CommRing A] [CommRing C]
    [Algebra A C] (y : C)
    (hsurjC : Function.Surjective ⇑((Ideal.Quotient.mk (Ideal.span {y})).comp (algebraMap A C))) :
    ∀ c : C, ∃ (β : A) (c' : C), c = algebraMap A C β + y * c' := by
  intro c
  obtain ⟨β, hβ⟩ := hsurjC (Ideal.Quotient.mk (Ideal.span {y}) c)
  rw [RingHom.comp_apply] at hβ
  have hmem : c - algebraMap A C β ∈ Ideal.span ({y} : Set C) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hβ, sub_self]
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton.1 hmem
  exact ⟨β, c', by linear_combination hc'⟩

private theorem exists_mul_eq_one_and_eq_algebraMap_add_mul {A C : Type u} [CommRing A]
    [CommRing C] [Algebra A C] (y : C) (𝔮 : Ideal C) (hy𝔮 : y ∈ 𝔮)
    (hunit : ∀ α : A, algebraMap A C α ∉ 𝔮 → IsUnit α)
    (hsplit : ∀ c : C, ∃ (β : A) (c' : C), c = algebraMap A C β + y * c') :
    ∀ u : C, u ∉ 𝔮 → ∃ (α α' : A) (c'' : C), α * α' = 1 ∧ u = algebraMap A C α + y * c'' := by
  intro u hu
  obtain ⟨α, c'', hc⟩ := hsplit u
  have hα : algebraMap A C α ∉ 𝔮 := fun hmem ↦
    hu (hc ▸ 𝔮.add_mem hmem (Ideal.mul_mem_right c'' 𝔮 hy𝔮))
  obtain ⟨α', hα'⟩ := (hunit α hα).exists_right_inv
  exact ⟨α, α', c'', hα', hc⟩

private theorem surjective_comp_algebraMap_of_adjoin_singleton {A C R : Type u} [CommRing A]
    [CommRing C] [CommRing R] [Algebra A C] [Algebra C R] [Algebra A R] (y : C) (𝔮 : Ideal C)
    [𝔮.IsPrime] [IsLocalization 𝔮.primeCompl R]
    (hsplit : ∀ c : C, ∃ (β : A) (c' : C), c = algebraMap A C β + y * c') {S : Type u}
    [CommRing S] (q : R →+* S) (hq : Function.Surjective q)
    (hstep : ∀ (c : C) (β : A) (c' : C), c = algebraMap A C β + y * c' →
      q (algebraMap C R c) = q (algebraMap A R β))
    (hden : ∀ u : C, u ∉ 𝔮 → ∃ (α α' : A) (c'' : C), α * α' = 1 ∧ u = algebraMap A C α + y * c'') :
    Function.Surjective (q.comp (algebraMap A R)) := by
  intro z
  obtain ⟨r, rfl⟩ := hq z
  obtain ⟨⟨c, u⟩, hru⟩ := IsLocalization.surj (M := 𝔮.primeCompl) r
  obtain ⟨β, c', hc⟩ := hsplit c
  obtain ⟨α, α', c'', hαα', hu⟩ := hden (u : C) (Ideal.mem_primeCompl_iff.1 u.2)
  have h1 := hstep c β c' hc
  have h2 := hstep (u : C) α c'' hu
  have key : q r * q (algebraMap A R α) = q (algebraMap A R β) := by
    rw [← h1, ← h2, ← map_mul, hru]
  have hinvq : q (algebraMap A R α) * q (algebraMap A R α') = 1 := by
    rw [← map_mul, ← map_mul, hαα', map_one, map_one]
  refine ⟨β * α', ?_⟩
  rw [RingHom.comp_apply, map_mul, map_mul]
  linear_combination (-(q (algebraMap A R α'))) * key + (q r) * hinvq

/-- Let `R` be the localization of `C` at `𝔮`, and suppose that each element of `C` outside `𝔮`
agrees modulo `y` with a unit of `A`. If `α ∈ A` lies in `yR`, then `α` lies in `yC`. -/
private theorem algebraMap_mem_span_singleton_of_isLocalization {A C R : Type u} [CommRing A]
    [CommRing C] [CommRing R] [Algebra A C] [Algebra C R] [Algebra A R] [IsScalarTower A C R]
    {y : C} {𝔮 : Ideal C} [𝔮.IsPrime] [IsLocalization 𝔮.primeCompl R]
    (hCR : Function.Injective (algebraMap C R))
    (hden : ∀ u : C, u ∉ 𝔮 → ∃ (α α' : A) (c : C), α * α' = 1 ∧ u = algebraMap A C α + y * c)
    {α : A} (hα : algebraMap A R α ∈ Ideal.span {algebraMap C R y}) :
    algebraMap A C α ∈ Ideal.span ({y} : Set C) := by
  obtain ⟨ρ, hρ⟩ := Ideal.mem_span_singleton.1 hα
  obtain ⟨⟨c, u⟩, hcu⟩ := IsLocalization.surj (M := 𝔮.primeCompl) ρ
  have heq : algebraMap A C α * (u : C) = y * c := hCR <| by
    rw [map_mul, map_mul, ← IsScalarTower.algebraMap_apply A C R, hρ, mul_assoc, hcu]
  obtain ⟨β, β', c', hinv, hu⟩ := hden (u : C) (Ideal.mem_primeCompl_iff.1 u.2)
  have hinv' : algebraMap A C β * algebraMap A C β' = 1 := by rw [← map_mul, hinv, map_one]
  refine Ideal.mem_span_singleton.2 ⟨(c - algebraMap A C α * c') * algebraMap A C β', ?_⟩
  rw [hu] at heq
  linear_combination algebraMap A C β' * heq - algebraMap A C α * hinv'

/-- Let `R` be the localization of `C = A[y]` at a prime `𝔮` that contains `y`, and let every
element of `A` outside `𝔮` be a unit. Then `A → R ⧸ yR` is surjective, with kernel `A ∩ yA`. -/
theorem surjective_and_ker_of_isLocalization {A C K R : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing C] [IsDomain C] [Field K] [CommRing R]
    [Algebra A C] [Algebra C K] [Algebra A K] [IsScalarTower A C K] [IsFractionRing A K]
    [Algebra C R] [Algebra A R] [IsScalarTower A C R]
    (hinj : Function.Injective (algebraMap C K))
    (y : C) (hgen : Algebra.adjoin A ({y} : Set C) = ⊤)
    (𝔮 : Ideal C) [𝔮.IsPrime] [IsLocalization 𝔮.primeCompl R] (hy𝔮 : y ∈ 𝔮)
    (hunit : ∀ α : A, algebraMap A C α ∉ 𝔮 → IsUnit α) :
    Function.Surjective
        ((Ideal.Quotient.mk (Ideal.span {algebraMap C R y})).comp (algebraMap A R)) ∧
      RingHom.ker ((Ideal.Quotient.mk (Ideal.span {algebraMap C R y})).comp (algebraMap A R))
        = (Submodule.span A {algebraMap C K y}).comap (Algebra.linearMap A K) := by
  obtain ⟨hsurjC, hkerC⟩ :=
    surjective_and_ker_quotient_span_singleton (A := A) (B := C) (K := K) hinj y hgen
  set J := (Submodule.span A {algebraMap C K y}).comap (Algebra.linearMap A K) with hJdef
  have hsplit := exists_eq_algebraMap_add_mul y hsurjC
  have hker (α : A) : algebraMap A C α ∈ Ideal.span ({y} : Set C) ↔ α ∈ J := by
    rw [← hkerC, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  set q := Ideal.Quotient.mk (Ideal.span {algebraMap C R y})
  have hstep (c : C) (β : A) (c' : C) (hc : c = algebraMap A C β + y * c') :
      q (algebraMap C R c) = q (algebraMap A R β) := by
    have hq0 : q (algebraMap C R y * algebraMap C R c') = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨_, rfl⟩)
    rw [hc, map_add, map_mul, map_add, ← IsScalarTower.algebraMap_apply A C R, hq0, add_zero]
  have hden := exists_mul_eq_one_and_eq_algebraMap_add_mul y 𝔮 hy𝔮 hunit hsplit
  have hCR : Function.Injective (algebraMap C R) :=
    IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors 𝔮)
  refine ⟨surjective_comp_algebraMap_of_adjoin_singleton y 𝔮 hsplit q
    Ideal.Quotient.mk_surjective hstep hden, le_antisymm (fun α hα ↦ ?_) (fun α hα ↦ ?_)⟩
  · exact (hker α).1 (algebraMap_mem_span_singleton_of_isLocalization hCR hden
      (Ideal.Quotient.eq_zero_iff_mem.1 hα))
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 ((hker α).2 hα)
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    exact ⟨algebraMap C R c, by rw [IsScalarTower.algebraMap_apply A C R, hc, map_mul]⟩

/-- The localization of a normal Noetherian domain at a height one prime is a one-dimensional
normal Noetherian local domain. -/
private theorem localization_props_of_height_eq_one {A V : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (𝔭 : Ideal A) [𝔭.IsPrime] (hh : 𝔭.height = 1)
    [CommRing V] [Algebra A V] [IsLocalization.AtPrime V 𝔭] :
    IsNoetherianRing V ∧ IsLocalRing V ∧ IsDomain V ∧ IsIntegrallyClosed V ∧
      ringKrullDim V = 1 :=
  ⟨IsLocalization.isNoetherianRing 𝔭.primeCompl V ‹_›, IsLocalization.AtPrime.isLocalRing V 𝔭,
    IsLocalization.isDomain_of_le_nonZeroDivisors V 𝔭.primeCompl_le_nonZeroDivisors,
    isIntegrallyClosed_of_isLocalization V 𝔭.primeCompl 𝔭.primeCompl_le_nonZeroDivisors,
    by rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔭 V, hh]; rfl⟩

private theorem exists_mul_eq_of_comap_span_singleton_le {A C K : Type u} [CommRing A]
    [CommRing C] [Field K] [Algebra A C] [Algebra C K] [Algebra A K] [IsScalarTower A C K]
    (hinj : Function.Injective (algebraMap C K)) (y : C) (𝔭 : Ideal A) [𝔭.IsPrime]
    (hJ : (Submodule.span A {algebraMap C K y}).comap (Algebra.linearMap A K) ≤ 𝔭)
    (hη : algebraMap C K y ≠ 0) [Algebra (Localization.AtPrime 𝔭) K]
    [IsFractionRing (Localization.AtPrime 𝔭) K] [IsDomain (Localization.AtPrime 𝔭)]
    [IsDiscreteValuationRing (Localization.AtPrime 𝔭)]
    (hmk : ∀ x : Localization.AtPrime 𝔭, ∀ z : K, algebraMap (Localization.AtPrime 𝔭) K x = z →
      ∃ a : A, ∃ s : 𝔭.primeCompl, z * algebraMap A K (s : A) = algebraMap A K a) :
    ∃ (a : A), ∃ s ∉ 𝔭, algebraMap A C s * y = algebraMap A C a := by
  obtain ⟨v, hv⟩ | ⟨v, hv⟩ := ValuationRing.isInteger_or_isInteger (Localization.AtPrime 𝔭)
    (algebraMap C K y)
  · obtain ⟨a, s, key⟩ := hmk v _ hv
    refine ⟨a, (s : A), s.2, hinj ?_⟩
    rw [map_mul, ← IsScalarTower.algebraMap_apply A C K, ← IsScalarTower.algebraMap_apply A C K]
    linear_combination key
  · obtain ⟨a, s, key⟩ := hmk v _ hv
    have hsn : (s : A) ∉ 𝔭 := s.2
    have key2 : algebraMap A K (s : A) = algebraMap C K y * algebraMap A K a := by
      rw [← key, ← mul_assoc, mul_inv_cancel₀ hη, one_mul]
    refine absurd (hJ ?_) hsn
    simp only [Submodule.mem_comap, Algebra.linearMap_apply, Submodule.mem_span_singleton]
    exact ⟨a, by rw [Algebra.smul_def, key2]; ring⟩

private theorem exists_mul_algebraMap_eq_of_atPrime {A K : Type u} [CommRing A] [Field K]
    [Algebra A K] (𝔭 : Ideal A) [𝔭.IsPrime] [Algebra (Localization.AtPrime 𝔭) K]
    [IsScalarTower A (Localization.AtPrime 𝔭) K] :
    ∀ x : Localization.AtPrime 𝔭, ∀ z : K, algebraMap (Localization.AtPrime 𝔭) K x = z → ∃ a : A,
      ∃ s : 𝔭.primeCompl, z * algebraMap A K (s : A) = algebraMap A K a := by
  intro x z hx
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj 𝔭.primeCompl x
  refine ⟨a, s, ?_⟩
  have h1 := congrArg (algebraMap (Localization.AtPrime 𝔭) K) hs
  rw [map_mul, hx, ← IsScalarTower.algebraMap_apply A (Localization.AtPrime 𝔭) K,
    ← IsScalarTower.algebraMap_apply A (Localization.AtPrime 𝔭) K] at h1
  exact h1

/-- Let `𝔭` be a prime of height one of the normal Noetherian domain `A`. If `𝔭` contains `A ∩ yA`,
then `y` lies in `A_𝔭`. -/
theorem exists_mul_eq_of_height_eq_one {A C K : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [CommRing C] [IsDomain C] [Field K]
    [Algebra A C] [Algebra C K] [Algebra A K] [IsScalarTower A C K] [IsFractionRing A K]
    (hinj : Function.Injective (algebraMap C K)) (y : C) (hy0 : y ≠ 0)
    (𝔭 : Ideal A) [𝔭.IsPrime] (hh : 𝔭.height = 1)
    (hJ : (Submodule.span A {algebraMap C K y}).comap (Algebra.linearMap A K) ≤ 𝔭) :
    ∃ a s : A, s ∉ 𝔭 ∧ algebraMap A C s * y = algebraMap A C a := by
  have hAinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  set η : K := algebraMap C K y with hη
  have hη0 : η ≠ 0 := fun h ↦ hy0 (hinj (by rw [← hη, h, map_zero]))
  -- `K` is a fraction field of the local ring `V` of `A` at `𝔭`.
  have hunit : ∀ s : 𝔭.primeCompl, IsUnit (algebraMap A K (s : A)) := fun s ↦
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hAinj).mpr fun h0 ↦ s.2 (h0 ▸ 𝔭.zero_mem))
  let _ : Algebra (Localization.AtPrime 𝔭) K :=
    (IsLocalization.lift (M := 𝔭.primeCompl) (g := algebraMap A K) hunit).toAlgebra
  have : IsScalarTower A (Localization.AtPrime 𝔭) K :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (IsLocalization.lift_eq hunit a).symm
  have : IsFractionRing (Localization.AtPrime 𝔭) K :=
    IsFractionRing.isFractionRing_of_isLocalization 𝔭.primeCompl _ K
      𝔭.primeCompl_le_nonZeroDivisors
  -- `V` is a normal Noetherian local domain of dimension one, hence a valuation ring.
  obtain ⟨hdom, hdvr⟩ := ((isDiscreteValuationRing_tfae (Localization.AtPrime 𝔭)).out 5 1).mp
    (localization_props_of_height_eq_one 𝔭 hh)
  have := hdom
  have := hdvr
  -- Clearing denominators in `V`: an element of `V` is a fraction over `A`.
  have hmk : ∀ x : Localization.AtPrime 𝔭, ∀ z : K,
      algebraMap (Localization.AtPrime 𝔭) K x = z →
      ∃ a : A, ∃ s : 𝔭.primeCompl, z * algebraMap A K (s : A) = algebraMap A K a :=
    exists_mul_algebraMap_eq_of_atPrime 𝔭
  -- Either `η` or `η⁻¹` lies in `V`; the latter exhibits an element of `J` outside `𝔭`.
  exact exists_mul_eq_of_comap_span_singleton_le hinj y 𝔭 hJ hη0 hmk

/-- The localization of a normal Noetherian domain at a prime of height one is a regular local
ring. -/
@[ega "IV 7.9.1" "partial"]
theorem isRegularLocalRing_of_height_eq_one {A V : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (𝔭 : Ideal A) [𝔭.IsPrime] (hh : 𝔭.height = 1)
    [CommRing V] [Algebra A V] [IsLocalization.AtPrime V 𝔭] : IsRegularLocalRing V := by
  have h3 : IsRegularLocalRing V ∧ ringKrullDim V = 1 :=
    ((isDiscreteValuationRing_tfae V).out 5 3).mp (localization_props_of_height_eq_one 𝔭 hh)
  exact h3.1

private theorem isLocalization_comap_primeCompl {A C T : Type u} [CommRing A] [CommRing C]
    [CommRing T] [Algebra A C] [Algebra A T] [Algebra C T] [IsScalarTower A C T]
    (hAC : Function.Injective (algebraMap A C)) (y : C) (hgen : Algebra.adjoin A ({y} : Set C) = ⊤)
    (a s : A) (hs : algebraMap A C s * y = algebraMap A C a) (q : Ideal C) [q.IsPrime]
    [IsLocalization q.primeCompl T] (hsq : algebraMap A C s ∉ q)
    (key : ∀ u : C, u ∉ q → ∀ (m : ℕ) (γ : A), algebraMap A C s ^ m * u = algebraMap A C γ →
    γ ∈ (q.comap (algebraMap A C)).primeCompl) :
    IsLocalization (q.comap (algebraMap A C)).primeCompl T := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have ht : algebraMap A C (t : A) ∈ q.primeCompl := t.2
    have := IsLocalization.map_units T (⟨algebraMap A C (t : A), ht⟩ : q.primeCompl)
    rwa [IsScalarTower.algebraMap_apply A C T]
  · intro z
    obtain ⟨⟨c, u⟩, hz⟩ := IsLocalization.surj q.primeCompl z
    obtain ⟨n, α, hn⟩ := exists_pow_mul_eq_algebraMap y hgen s a hs c
    obtain ⟨m, γ, hm⟩ := exists_pow_mul_eq_algebraMap y hgen s a hs (u : C)
    have hγ : γ ∈ (q.comap (algebraMap A C)).primeCompl := key (u : C) u.2 m γ hm
    have hsm : s ∈ (q.comap (algebraMap A C)).primeCompl := hsq
    refine ⟨⟨α * s ^ m, ⟨γ * s ^ n, mul_mem hγ (pow_mem hsm n)⟩⟩, ?_⟩
    have Hn : algebraMap C T (algebraMap A C s) ^ n * algebraMap C T c
        = algebraMap C T (algebraMap A C α) := by
      rw [← map_pow, ← map_mul, hn]
    have Hm : algebraMap C T (algebraMap A C s) ^ m * algebraMap C T (u : C)
        = algebraMap C T (algebraMap A C γ) := by
      rw [← map_pow, ← map_mul, hm]
    change z * algebraMap A T (γ * s ^ n) = algebraMap A T (α * s ^ m)
    simp only [IsScalarTower.algebraMap_apply A C T, map_mul, map_pow]
    rw [← Hm, ← Hn, ← hz]
    ring
  · intro x x' hxx
    rw [IsScalarTower.algebraMap_apply A C T, IsScalarTower.algebraMap_apply A C T] at hxx
    obtain ⟨u, hu⟩ := IsLocalization.exists_of_eq (M := q.primeCompl) (S := T) hxx
    obtain ⟨m, γ, hm⟩ := exists_pow_mul_eq_algebraMap y hgen s a hs (u : C)
    refine ⟨⟨γ, key (u : C) u.2 m γ hm⟩, hAC ?_⟩
    change algebraMap A C (γ * x) = algebraMap A C (γ * x')
    rw [map_mul, map_mul, ← hm, mul_assoc, mul_assoc, hu]

/-- Let `y = a/s` with `s ∉ 𝔮`. Then the localization of `C = A[y]` at `𝔮` is a localization of `A`
at `𝔮 ∩ A`. -/
theorem isLocalization_of_comap {A C T : Type u} [CommRing A] [CommRing C] [CommRing T]
    [Algebra A C] [Algebra A T] [Algebra C T] [IsScalarTower A C T]
    (hAC : Function.Injective (algebraMap A C))
    (y : C) (hgen : Algebra.adjoin A ({y} : Set C) = ⊤) (a s : A)
    (hs : algebraMap A C s * y = algebraMap A C a)
    (q : Ideal C) [q.IsPrime] [IsLocalization q.primeCompl T]
    (hsq : algebraMap A C s ∉ q) :
    IsLocalization (q.comap (algebraMap A C)).primeCompl T := by
  have hqp : q.IsPrime := inferInstance
  -- Clearing a denominator out of an element outside `𝔮` keeps it outside `𝔭 = 𝔮 ∩ A`.
  have key : ∀ u : C, u ∉ q → ∀ (m : ℕ) (γ : A),
      algebraMap A C s ^ m * u = algebraMap A C γ →
      γ ∈ (q.comap (algebraMap A C)).primeCompl := by
    intro u hu m γ hγ hmem
    have hmem' : algebraMap A C γ ∈ q := hmem
    rw [← hγ] at hmem'
    rcases hqp.mem_or_mem hmem' with h | h
    · exact hsq (hqp.mem_of_pow_mem m h)
    · exact hu h
  exact isLocalization_comap_primeCompl hAC y hgen a s hs q hsq key

/-- Let `y = a/s`, let `𝔮` be a prime of `C = A[y]` and `p` a prime of `C_𝔮` that does not contain
`s`. Then the localization of `C_𝔮` at `p` is a localization of `A` at `p ∩ A`. -/
private theorem isLocalization_atPrime_comap_localization {A C : Type u} [CommRing A] [CommRing C]
    [Algebra A C] (hAC : Function.Injective (algebraMap A C)) {y : C}
    (hgen : Algebra.adjoin A ({y} : Set C) = ⊤) {a s : A}
    (hsy : algebraMap A C s * y = algebraMap A C a) (𝔮 : Ideal C) [𝔮.IsPrime]
    (p : Ideal (Localization.AtPrime 𝔮)) [p.IsPrime]
    (hs : s ∉ p.comap (algebraMap A (Localization.AtPrime 𝔮))) :
    IsLocalization (p.comap (algebraMap A (Localization.AtPrime 𝔮))).primeCompl
      (Localization.AtPrime p) := by
  let q : Ideal C := p.comap (algebraMap C (Localization.AtPrime 𝔮))
  have : IsLocalization.AtPrime (Localization.AtPrime p) q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization 𝔮.primeCompl _ p
  have hq : q.comap (algebraMap A C) = p.comap (algebraMap A (Localization.AtPrime 𝔮)) := by
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hpc : (q.comap (algebraMap A C)).primeCompl =
      (p.comap (algebraMap A (Localization.AtPrime 𝔮))).primeCompl := by
    ext b
    simp only [Ideal.mem_primeCompl_iff, hq]
  rw [← hpc]
  exact isLocalization_of_comap hAC y hgen a s hsy q fun h ↦ hs (hq.le h)

private theorem isRegularLocalRing_and_height_eq_one_of_comap_mem {A C K : Type u} [CommRing A]
    [IsDomain A] [IsIntegrallyClosed A] [CommRing C] [IsDomain C] [Field K] [Algebra A C]
    [Algebra C K] [Algebra A K] [IsScalarTower A C K] [IsFractionRing A K]
    (hinj : Function.Injective (algebraMap C K)) (y : C) (hgen : Algebra.adjoin A ({y} : Set C) = ⊤)
    (hy0 : y ≠ 0) (𝔮 : Ideal C) [𝔮.IsPrime] [IsNoetherianRing A]
    (p : Ideal (Localization.AtPrime 𝔮)) [p.IsPrime]
    (hp : p.comap (algebraMap A (Localization.AtPrime 𝔮)) ∈ associatedPrimes A
      (A ⧸ (Submodule.span A {algebraMap C K y}).comap (Algebra.linearMap A K))) :
    IsRegularLocalRing (Localization.AtPrime p) ∧ p.height = 1 := by
  set R := Localization.AtPrime 𝔮
  have hAC : Function.Injective (algebraMap A C) :=
    injective_algebraMap_of_isFractionRing (K := K)
  have hzne : algebraMap C K y ≠ 0 := fun h ↦ hy0 (hinj (by rw [h, map_zero]))
  set 𝔭 : Ideal A := p.comap (algebraMap A R) with h𝔭def
  have : 𝔭.IsPrime := Ideal.comap_isPrime _ _
  have h𝔭h : 𝔭.height = 1 :=
    ((associatedPrimes_minimal_and_height_eq_one_and_iInf_localization_eq_bot
      (R := A) K).2.2 (algebraMap C K y) hzne 𝔭 hp).2
  obtain ⟨a, s, hs, hsy⟩ := exists_mul_eq_of_height_eq_one (C := C) hinj y hy0 𝔭 h𝔭h
    (DCAG.AnalyticallyUnramified.NagataDomain.le_of_mem_associatedPrimes hp)
  have : IsLocalization 𝔭.primeCompl (Localization.AtPrime p) :=
    isLocalization_atPrime_comap_localization hAC hgen hsy 𝔮 p hs
  refine ⟨isRegularLocalRing_of_height_eq_one 𝔭 h𝔭h, ?_⟩
  have h := (IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)).symm.trans
    (IsLocalization.AtPrime.ringKrullDim_eq_height 𝔭 (Localization.AtPrime p))
  rw [h𝔭h] at h
  exact_mod_cast h

/-- Let `A` be a Nagata ring, `R` an `A`-algebra and `I` an ideal of `R` such that `A → R ⧸ I` is
surjective. Then `R ⧸ p` is analytically unramified for each prime `p ⊇ I` for which it is local. -/
private theorem isAnalyticallyUnramified_quotient_of_surjective {A R : Type u} [CommRing A]
    [CommRing R] [Algebra A R] (hA : IsNagataRing A) {I : Ideal R}
    (hsurj : Function.Surjective ((Ideal.Quotient.mk I).comp (algebraMap A R)))
    (p : Ideal R) [p.IsPrime] [IsLocalRing (R ⧸ p)] (hle : I ≤ p) :
    IsAnalyticallyUnramified (R ⧸ p) := by
  have hsurj' : Function.Surjective (algebraMap A (R ⧸ p)) := by
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.factor_surjective hle z
    obtain ⟨b, rfl⟩ := hsurj w
    exact ⟨b, (Ideal.Quotient.factor_mk _ _).symm⟩
  exact IsAnalyticallyUnramified.of_isNagataRing (isNagataRing_of_ringEquiv
    (RingHom.quotientKerEquivOfSurjective hsurj') (isNagataRing_quotient hA _))

private theorem isN1_atPrime_of_surjective {A C K : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing C] [IsDomain C] [Field K] [Algebra A C] [Algebra C K]
    [Algebra A K] [IsScalarTower A C K] [IsFractionRing A K] (hA : IsNagataRing A)
    (hinj : Function.Injective (algebraMap C K)) (y : C) (hgen : Algebra.adjoin A ({y} : Set C) = ⊤)
    (hy0 : y ≠ 0) (𝔮 : Ideal C) [𝔮.IsPrime] (hy𝔮 : y ∈ 𝔮) [IsNoetherianRing A]
    [IsDomain (Localization.AtPrime 𝔮)] [IsNoetherianRing (Localization.AtPrime 𝔮)]
    (hsurj : Function.Surjective ((Ideal.Quotient.mk (Ideal.span
      {algebraMap C (Localization.AtPrime 𝔮) y})).comp (algebraMap A (Localization.AtPrime 𝔮))))
    (key : ∀ p : Ideal (Localization.AtPrime 𝔮), p ∈ associatedPrimes (Localization.AtPrime 𝔮)
        (Localization.AtPrime 𝔮 ⧸ Ideal.span {algebraMap C (Localization.AtPrime 𝔮) y}) →
      p.comap (algebraMap A (Localization.AtPrime 𝔮)) ∈ associatedPrimes A
        (A ⧸ (Submodule.span A {algebraMap C K y}).comap (Algebra.linearMap A K))) :
    IsN1 (Localization.AtPrime 𝔮) := by
  set R := Localization.AtPrime 𝔮
  set x : R := algebraMap C R y
  have hCR : Function.Injective (algebraMap C R) :=
    IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors 𝔮)
  have hx0 : x ≠ 0 := (map_ne_zero_iff _ hCR).2 hy0
  have hxm : x ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R 𝔮 y).2 hy𝔮
  have hmain (p : Ideal R) (_ : p.IsPrime) (hp : p ∈ associatedPrimes R (R ⧸ Ideal.span {x})) :
      IsRegularLocalRing (Localization.AtPrime p) ∧ p.height = 1 :=
    isRegularLocalRing_and_height_eq_one_of_comap_mem hinj y hgen hy0 𝔮 p (key p hp)
  have hle {p : Ideal R} (hp : p ∈ associatedPrimes R (R ⧸ Ideal.span {x})) :
      Ideal.span {x} ≤ p :=
    DCAG.AnalyticallyUnramified.NagataDomain.le_of_mem_associatedPrimes hp
  refine (isAnalyticallyUnramified_iff_minimalPrimes_and_isN1 R).2
    (IsAnalyticallyUnramified.of_associatedPrimes_quotient_span_singleton
      (mem_nonZeroDivisors_of_ne_zero hx0) hxm (fun p hp ↦ ?_) fun p _ _ hp ↦
      ⟨(hmain p _ hp).1, isAnalyticallyUnramified_quotient_of_surjective hA hsurj p (hle hp)⟩)
  have : p.IsPrime := hp.1
  exact DCAG.AnalyticallyUnramified.NagataDomain.mem_minimalPrimes_of_height_eq_one hx0
    (hle hp (Ideal.mem_span_singleton_self x)) (hmain p hp.1 hp).2

/-- Let `A` be a normal Nagata domain and `𝔮` a prime of `C = A[y]` that contains `y`, such that
every element of `A` outside `𝔮` is a unit. Then `C_𝔮` is N-1. -/
theorem isN1_atPrime_of_mem {A C K : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing C] [IsDomain C] [Field K] [Algebra A C] [Algebra C K] [Algebra A K]
    [IsScalarTower A C K] [IsFractionRing A K]
    (hA : IsNagataRing A) (hinj : Function.Injective (algebraMap C K))
    (y : C) (hgen : Algebra.adjoin A ({y} : Set C) = ⊤) (hy0 : y ≠ 0)
    (𝔮 : Ideal C) [𝔮.IsPrime] (hy𝔮 : y ∈ 𝔮)
    (hunit : ∀ α : A, algebraMap A C α ∉ 𝔮 → IsUnit α) :
    IsN1 (Localization.AtPrime 𝔮) := by
  have : IsNoetherianRing A := hA.1
  have : IsNoetherianRing C := isNoetherianRing_of_adjoin_singleton y hgen
  set R := Localization.AtPrime 𝔮
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing 𝔮.primeCompl R inferInstance
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R 𝔮
  have : IsDomain R :=
    IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors 𝔮)
  obtain ⟨hsurj, hker⟩ := surjective_and_ker_of_isLocalization (R := R) hinj y hgen 𝔮 hy𝔮 hunit
  set x : R := algebraMap C R y
  set J : Ideal A := (Submodule.span A {algebraMap C K y}).comap (Algebra.linearMap A K)
  have hsurj' : Function.Surjective (Algebra.ofId A (R ⧸ Ideal.span {x})) := hsurj
  have hker' : RingHom.ker (Algebra.ofId A (R ⧸ Ideal.span {x})) = J := hker
  have eAlg : (A ⧸ J) ≃ₐ[A] (R ⧸ Ideal.span {x}) :=
    (Ideal.quotientEquivAlgOfEq A hker'.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj')
  have key : ∀ p : Ideal R, p ∈ associatedPrimes R (R ⧸ Ideal.span {x}) →
      p.comap (algebraMap A R) ∈ associatedPrimes A (A ⧸ J) := by
    intro p hp
    have : p.IsPrime := hp.1
    obtain ⟨m, hm⟩ := hp.2
    refine (LinearEquiv.isAssociatedPrime_iff eAlg.toLinearEquiv).2 ⟨Ideal.comap_isPrime _ _, m, ?_⟩
    rw [hm, Ideal.comap_radical]
    congr 1
    ext a
    simp only [Ideal.mem_comap, Submodule.mem_colon_singleton, Submodule.mem_bot,
      IsScalarTower.algebraMap_smul]
  exact isN1_atPrime_of_surjective hA hinj y hgen hy0 𝔮 hy𝔮 hsurj key

end MonogenicN1
