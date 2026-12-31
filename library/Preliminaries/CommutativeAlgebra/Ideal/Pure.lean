/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/Pure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Support

/-!
# Pure ideals

An ideal `I` is pure if `R ⧸ I` is flat over `R` (Mathlib's `Ideal.Pure`).

## Main definitions

* `purifyIdeal`: the ideal of the `x` with `x * f = x` for some `f ∈ J`.

## Main results

* `Ideal.pure_tfae`: eleven equivalent conditions for an ideal to be pure.
* `exists_pure_zeroLocus_eq`: a closed subset of `Spec R` that is stable under generalization is
  `V(I)` for a pure ideal `I`.

## References

* [Stacks Project, Tag 04PS](https://stacks.math.columbia.edu/tag/04PS)
-/

@[expose] public section

namespace DCAG.IdealTheory.PureIdealTFAE

open PrimeSpectrum

variable {R : Type*} [CommRing R] {I : Ideal R}

/-! ### The multiplicative set `1 + I` -/

/-- Membership in the multiplicative set `1 + I`, spelled as the submonoid of elements mapping to
`1` in `R ⧸ I`. -/
private lemma mem_onePlus {x : R} :
    x ∈ Submonoid.comap (Ideal.Quotient.mk I).toMonoidHom ⊥ ↔ x - 1 ∈ I := by
  simp [Ideal.Quotient.mk_eq_one_iff_sub_mem]

/-- One minus an element of `I` lies in `1 + I`. -/
private lemma one_sub_mem_onePlus {y : R} (hy : y ∈ I) :
    1 - y ∈ Submonoid.comap (Ideal.Quotient.mk I).toMonoidHom ⊥ := by
  rw [mem_onePlus]
  simpa using I.neg_mem hy

/-- If every `x ∈ I` satisfies `x = x * y` for some `y ∈ I`, then `R ⧸ I` is the localization of `R`
at `1 + I`. -/
private lemma isLocalization_quotient_of_forall_exists_eq_mul
    (h : ∀ x ∈ I, ∃ y ∈ I, x = x * y) :
    IsLocalization (Submonoid.comap (Ideal.Quotient.mk I).toMonoidHom ⊥) (R ⧸ I) where
  map_units s := by
    rw [Ideal.Quotient.algebraMap_eq]
    exact (Submonoid.mem_bot.1 s.2 : Ideal.Quotient.mk I s.1 = 1) ▸ isUnit_one
  surj z := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨⟨r, 1⟩, by simp⟩
  exists_of_eq {x y} hxy := by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq] at hxy
    obtain ⟨z, hz, hzeq⟩ := h _ hxy
    refine ⟨⟨1 - z, one_sub_mem_onePlus hz⟩, ?_⟩
    have : (x - y) * (1 - z) = 0 := by rw [mul_sub, mul_one, ← hzeq, sub_self]
    linear_combination this

/-! ### The kernel of `R → (1 + I)⁻¹R` -/

/-- The kernel of `R → (1 + I)⁻¹R` is always contained in `I`. -/
private lemma ker_algebraMap_le (A : Type*) [CommRing A] [Algebra R A]
    [IsLocalization (Submonoid.comap (Ideal.Quotient.mk I).toMonoidHom ⊥) A] :
    RingHom.ker (algebraMap R A) ≤ I := by
  intro x hx
  obtain ⟨m, hm⟩ :=
    (IsLocalization.map_eq_zero_iff
      (Submonoid.comap (Ideal.Quotient.mk I).toMonoidHom ⊥) A x).1 hx
  have : x = -((m.1 - 1) * x) := by linear_combination hm
  exact this ▸ I.neg_mem (I.mul_mem_right _ (mem_onePlus.1 m.2))

/-- If `x ∈ I` implies `x = x * y` for some `y ∈ I`, then `I` is contained in the kernel of
`R → (1 + I)⁻¹R`. -/
private lemma le_ker_algebraMap_of_forall_exists_eq_mul (A : Type*) [CommRing A] [Algebra R A]
    [IsLocalization (Submonoid.comap (Ideal.Quotient.mk I).toMonoidHom ⊥) A]
    (h : ∀ x ∈ I, ∃ y ∈ I, x = x * y) : I ≤ RingHom.ker (algebraMap R A) := by
  intro x hx
  obtain ⟨y, hy, hyeq⟩ := h x hx
  refine (IsLocalization.map_eq_zero_iff
    (Submonoid.comap (Ideal.Quotient.mk I).toMonoidHom ⊥) A x).2
      ⟨⟨1 - y, one_sub_mem_onePlus hy⟩, ?_⟩
  change (1 - y) * x = 0
  linear_combination hyeq

/-! ### Localizations at primes -/

/-- If `I` is not contained in the prime `p`, then `I` generates the unit ideal in `R_p`. -/
private lemma map_atPrime_eq_top_of_not_le {p : Ideal R} [p.IsPrime] (h : ¬ I ≤ p) :
    I.map (algebraMap R (Localization.AtPrime p)) = ⊤ := by
  obtain ⟨x, hxI, hxp⟩ := IsConcreteLE.not_le_iff_exists.1 h
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hxI)
    (IsLocalization.map_units _ (⟨x, hxp⟩ : p.primeCompl))

/-- If `I` is contained in the prime `p`, then `I` does not generate the unit ideal in `R_p`. -/
private lemma map_atPrime_ne_top_of_le {p : Ideal R} [p.IsPrime] (h : I ≤ p) :
    I.map (algebraMap R (Localization.AtPrime p)) ≠ ⊤ := by
  refine fun htop ↦ (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime p)).ne_top ?_
  refine top_le_iff.1 (htop ▸ ?_)
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.map_mono h

/-- The kernel of `R → R_p` is contained in `p`. -/
private lemma ker_atPrime_le {p : PrimeSpectrum R} :
    RingHom.ker (algebraMap R (Localization.AtPrime p.asIdeal)) ≤ p.asIdeal := by
  intro x hx
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl _ x).1 hx
  exact (p.isPrime.mem_or_mem (hs ▸ p.asIdeal.zero_mem)).resolve_left s.2

/-- A prime lies outside the support of `I` exactly when `I` dies in the localization at it. -/
private lemma notMem_support_iff_le_ker {p : PrimeSpectrum R} :
    p ∉ Module.support R I ↔
      I ≤ RingHom.ker (algebraMap R (Localization.AtPrime p.asIdeal)) := by
  rw [Module.notMem_support_iff']
  refine ⟨fun h x hx ↦ ?_, fun h m ↦ ?_⟩
  · obtain ⟨r, hr, hrx⟩ := h ⟨x, hx⟩
    refine (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl _ x).2 ⟨⟨r, hr⟩, ?_⟩
    simpa [Submodule.coe_smul_of_tower, Subtype.ext_iff] using hrx
  · obtain ⟨r, hr⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl _ m.1).1 (h m.2)
    exact ⟨r.1, r.2, by ext; simpa using hr⟩

/-! ### From the pointwise condition back to the equational one -/

/-- If `I` localizes to `⊥` or to `⊤` at every prime, then every `x ∈ I` satisfies `x = x * y`
for some `y ∈ I`. -/
private lemma forall_exists_eq_mul_of_forall_map_atPrime_eq
    (h : ∀ p : PrimeSpectrum R,
      I.map (algebraMap R (Localization.AtPrime p.asIdeal)) = ⊥ ∨
        I.map (algebraMap R (Localization.AtPrime p.asIdeal)) = ⊤) :
    ∀ x ∈ I, ∃ y ∈ I, x = x * y := by
  intro x hx
  set K : Ideal R := (I * Ideal.span {x}).colon (Ideal.span {x})
  have hIK : I ≤ K := by
    intro a ha
    refine Submodule.mem_colon.2 fun s hs ↦ ?_
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    rw [smul_eq_mul, ← mul_assoc, mul_comm a c, mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ha (Ideal.mem_span_singleton_self x))
  have hKtop : K = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hKm⟩ := K.exists_le_maximal hne
    have := hm.isPrime
    have hIm : I ≤ m := hIK.trans hKm
    have hker : I ≤ RingHom.ker (algebraMap R (Localization.AtPrime m)) :=
      (Ideal.map_eq_bot_iff_le_ker _).1 <|
        (h ⟨m, hm.isPrime⟩).resolve_right (map_atPrime_ne_top_of_le hIm)
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ x).1 (hker hx)
    refine s.2 (hKm (Submodule.mem_colon.2 fun t ht ↦ ?_))
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ht
    have : (s : R) • (c * x) = 0 := by
      rw [smul_eq_mul, ← mul_assoc, mul_comm (s : R) c, mul_assoc, hs, mul_zero]
    rw [this]
    exact Submodule.zero_mem _
  have hmem : x ∈ I * Ideal.span {x} := by
    have := Submodule.mem_colon.1 (hKtop.ge (Submodule.mem_top : (1 : R) ∈ ⊤)) x
      (Ideal.mem_span_singleton_self x)
    simpa using this
  obtain ⟨z, hz, hzx⟩ := Ideal.mem_mul_span_singleton.1 hmem
  exact ⟨z, hz, by rw [mul_comm]; exact hzx.symm⟩

/-! ### The finite uniform version -/

/-- Finitely many elements of `I`, each of the form `x = x * y` with `y ∈ I`, admit a single such
`y`: if `1 - yᵢ` kills `xᵢ`, then `1 - y := ∏ (1 - yᵢ)` kills all of them at once. -/
private lemma exists_mem_forall_eq_mul (h : ∀ x ∈ I, ∃ y ∈ I, x = x * y) (s : Finset R)
    (hs : (s : Set R) ⊆ I) : ∃ y ∈ I, ∀ x ∈ s, x = x * y := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, I.zero_mem, by simp⟩
  | insert a t ha ih =>
    have hat : (t : Set R) ⊆ I := fun z hz ↦ hs (by simp [hz])
    have haI : a ∈ I := hs (by simp)
    obtain ⟨y, hy, hyt⟩ := ih hat
    obtain ⟨z, hz, hza⟩ := h a haI
    refine ⟨y + z - y * z, sub_mem (add_mem hy hz) (I.mul_mem_left _ hz), ?_⟩
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hwt
    · linear_combination (1 - y) * hza
    · linear_combination (1 - z) * hyt w hwt

/-! ### The equivalences -/

private lemma forall_exists_eq_mul_of_ker_eq
    (h : RingHom.ker (algebraMap R
      (Localization (Submonoid.comap (Ideal.Quotient.mk I).toMonoidHom ⊥))) = I) :
    ∀ x ∈ I, ∃ y ∈ I, x = x * y := by
  intro x hx
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.comap (Ideal.Quotient.mk I).toMonoidHom ⊥) _ x).1 (h.ge hx)
  refine ⟨1 - m.1, ?_, by linear_combination hm⟩
  simpa using I.neg_mem (mem_onePlus.1 m.2)

private lemma map_atPrime_eq_bot_or_eq_top (h : ∀ x ∈ I, ∃ y ∈ I, x = x * y) (p : PrimeSpectrum R) :
    I.map (algebraMap R (Localization.AtPrime p.asIdeal)) = ⊥ ∨
      I.map (algebraMap R (Localization.AtPrime p.asIdeal)) = ⊤ := by
  by_cases hle : I ≤ p.asIdeal
  · exact .inl ((Ideal.map_eq_bot_iff_le_ker _).2
      (Ideal.le_ker_atPrime_of_forall_exists_eq_mul h hle))
  · exact .inr (map_atPrime_eq_top_of_not_le hle)

/-- The ideal `I` localizes to `⊥` or to `⊤` at every prime if and only if its support is the
complement of `V(I)`. -/
private lemma forall_map_atPrime_eq_iff_support_eq :
    (∀ p : PrimeSpectrum R, I.map (algebraMap R (Localization.AtPrime p.asIdeal)) = ⊥ ∨
        I.map (algebraMap R (Localization.AtPrime p.asIdeal)) = ⊤) ↔
      Module.support R I = (PrimeSpectrum.zeroLocus (I : Set R))ᶜ := by
  have h (p : PrimeSpectrum R) : p ∉ Module.support R I ↔
      I.map (algebraMap R (Localization.AtPrime p.asIdeal)) = ⊥ :=
    notMem_support_iff_le_ker.trans (Ideal.map_eq_bot_iff_le_ker _).symm
  have h' (p : PrimeSpectrum R) : I ≤ p.asIdeal ↔
      I.map (algebraMap R (Localization.AtPrime p.asIdeal)) ≠ ⊤ :=
    ⟨map_atPrime_ne_top_of_le, fun h ↦ not_not.1 fun h' ↦ h (map_atPrime_eq_top_of_not_le h')⟩
  simp only [Set.ext_iff, Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
    h']
  refine forall_congr' fun p ↦ ?_
  have hbot : I.map (algebraMap R (Localization.AtPrime p.asIdeal)) = ⊥ →
      I.map (algebraMap R (Localization.AtPrime p.asIdeal)) ≠ ⊤ :=
    fun h ↦ h ▸ bot_ne_top
  have := h p
  tauto

/-- For an ideal `I` of a commutative ring `R` the following are equivalent: (1) `I` is pure, i.e.
`R ⧸ I` is flat over `R`; (2) `I ⊓ J = I * J` for every ideal `J`; (3) the same for every finitely
generated `J`; (4) the same for every principal `J`; (5) every `x ∈ I` satisfies `x = x * y` for
some `y ∈ I`; (6) finitely many elements of `I` admit a common such `y`; (7) `I` localizes to `⊥` or
to `⊤` at every prime; (8) the support of `I` is the complement of `V(I)`; (9) `I` is the kernel of
`R → (1 + I)⁻¹R`; (10) `R ⧸ I` is `R`-algebra isomorphic to a localization of `R`; (11) `R ⧸ I` is
`R`-algebra isomorphic to `(1 + I)⁻¹R`. -/
@[stacks 04PS]
theorem _root_.Ideal.pure_tfae {R : Type*} [CommRing R] (I : Ideal R) :
    List.TFAE
      [I.Pure,
       ∀ J : Ideal R, I ⊓ J = I * J,
       ∀ J : Ideal R, J.FG → I ⊓ J = I * J,
       ∀ x : R, I ⊓ Ideal.span {x} = I * Ideal.span {x},
       ∀ x ∈ I, ∃ y ∈ I, x = x * y,
       ∀ s : Finset R, (s : Set R) ⊆ I → ∃ y ∈ I, ∀ x ∈ s, x = x * y,
       ∀ p : PrimeSpectrum R,
         I.map (algebraMap R (Localization.AtPrime p.asIdeal)) = ⊥ ∨
           I.map (algebraMap R (Localization.AtPrime p.asIdeal)) = ⊤,
       Module.support R I = (PrimeSpectrum.zeroLocus (I : Set R))ᶜ,
       RingHom.ker (algebraMap R
         (Localization (Submonoid.comap (Ideal.Quotient.mk I).toMonoidHom ⊥))) = I,
       ∃ S : Submonoid R, Nonempty ((R ⧸ I) ≃ₐ[R] Localization S),
       Nonempty ((R ⧸ I) ≃ₐ[R]
         Localization (Submonoid.comap (Ideal.Quotient.mk I).toMonoidHom ⊥))] := by
  tfae_have 1 → 2 := fun _ J ↦ I.inf_eq_mul_of_pure J
  tfae_have 2 → 3 := fun h J _ ↦ h J
  tfae_have 3 → 1 := fun h ↦ Ideal.Pure.of_inf_eq_mul I fun {J} hJ ↦ h J hJ
  tfae_have 2 → 4 := fun h x ↦ h _
  tfae_have 4 → 5 := fun h x hx ↦ by
    obtain ⟨z, hz, hzx⟩ := Ideal.mem_mul_span_singleton.1
      (h x ▸ Submodule.mem_inf.2 ⟨hx, Ideal.mem_span_singleton_self x⟩)
    exact ⟨z, hz, hzx.symm.trans (mul_comm _ _)⟩
  tfae_have 5 → 2 := fun h J ↦ le_antisymm (fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := h x hx.1
    exact hyx ▸ mul_comm x y ▸ Ideal.mul_mem_mul hy hx.2) Ideal.mul_le_inf
  tfae_have 5 → 6 := exists_mem_forall_eq_mul
  tfae_have 6 → 5 := fun h x hx ↦ by simpa using h {x} (by simpa using hx)
  tfae_have 5 → 7 := map_atPrime_eq_bot_or_eq_top
  tfae_have 7 → 5 := forall_exists_eq_mul_of_forall_map_atPrime_eq
  tfae_have 7 ↔ 8 := forall_map_atPrime_eq_iff_support_eq
  tfae_have 5 → 9 := fun h ↦
    le_antisymm (ker_algebraMap_le _) (le_ker_algebraMap_of_forall_exists_eq_mul _ h)
  tfae_have 9 → 5 := forall_exists_eq_mul_of_ker_eq
  tfae_have 5 → 11 := fun h ↦ by
    have := isLocalization_quotient_of_forall_exists_eq_mul h
    exact ⟨IsLocalization.algEquiv (Submonoid.comap (Ideal.Quotient.mk I).toMonoidHom ⊥)
      (R ⧸ I) (Localization (Submonoid.comap (Ideal.Quotient.mk I).toMonoidHom ⊥))⟩
  tfae_have 11 → 10 := fun ⟨e⟩ ↦ ⟨_, ⟨e⟩⟩
  tfae_have 10 → 1 := fun ⟨S, ⟨e⟩⟩ ↦ by
    have : Module.Flat R (Localization S) := IsLocalization.flat _ S
    exact Module.Flat.of_linearEquiv e.toLinearEquiv
  tfae_finish

end DCAG.IdealTheory.PureIdealTFAE

open PrimeSpectrum

/-- If `x * y = x`, then `x * yⁿ = x` for all `n`. -/
private lemma mul_pow_eq_self {R : Type*} [CommRing R] {x y : R} (h : x * y = x) :
    ∀ n : ℕ, x * y ^ n = x
  | 0 => by simp
  | n + 1 => by rw [pow_succ, ← mul_assoc, mul_pow_eq_self h n, h]

/-- The ideal of the `x` with `x * f = x` for some `f ∈ J`. -/
def purifyIdeal {R : Type*} [CommRing R] (J : Ideal R) : Ideal R where
  carrier := {x : R | ∃ f ∈ J, x * f = x}
  zero_mem' := ⟨0, J.zero_mem, zero_mul 0⟩
  add_mem' := by
    rintro a b ⟨f, hf, haf⟩ ⟨g, hg, hbg⟩
    refine ⟨f + (1 - f) * g, J.add_mem hf (J.mul_mem_left _ hg), ?_⟩
    linear_combination (1 - g) * haf + (1 - f) * hbg
  smul_mem' := by
    rintro r a ⟨f, hf, haf⟩
    exact ⟨f, hf, by rw [smul_eq_mul]; linear_combination r * haf⟩

/-- `purifyIdeal J` is contained in `J`. -/
theorem purifyIdeal_le {R : Type*} [CommRing R] (J : Ideal R) : purifyIdeal J ≤ J := by
  rintro x ⟨f, hf, hxf⟩
  exact hxf ▸ J.mul_mem_left _ hf

/-- If `J` lies in the radical of `purifyIdeal J`, then `purifyIdeal J` is pure. -/
theorem purifyIdeal_pure_of_le_radical {R : Type*} [CommRing R] (J : Ideal R)
    (hle : J ≤ (purifyIdeal J).radical) : (purifyIdeal J).Pure := by
  have h : _ ↔ ∀ x ∈ purifyIdeal J, ∃ y ∈ purifyIdeal J, x = x * y := (purifyIdeal J).pure_tfae.out
    1 5
  refine h.mpr ?_
  rintro x ⟨f, hf, hxf⟩
  obtain ⟨n, hfn⟩ := Ideal.mem_radical_iff.mp (hle hf)
  refine ⟨f ^ (n + 1), pow_succ f n ▸ (purifyIdeal J).mul_mem_right _ hfn, ?_⟩
  exact (mul_pow_eq_self hxf _).symm

/-- A prime `p` containing `purifyIdeal J` contains a prime `q` with `q + J ≠ R`. -/
private lemma exists_isPrime_le_sup_ne_top {R : Type*} [CommRing R] {J p : Ideal R} [p.IsPrime]
    (h : purifyIdeal J ≤ p) : ∃ q ≤ p, q.IsPrime ∧ q ⊔ J ≠ ⊤ := by
  let T : Submonoid R := Submonoid.comap (Ideal.Quotient.mk J).toMonoidHom ⊥
  have hT (x : R) : x ∈ T ↔ x - 1 ∈ J := by simp [T, Ideal.Quotient.mk_eq_one_iff_sub_mem]
  have h0 : Disjoint ((⊥ : Ideal R) : Set R) (p.primeCompl ⊔ T : Submonoid R) := by
    simp only [Submodule.bot_coe, Set.disjoint_singleton_left, SetLike.mem_coe, Submonoid.mem_sup,
      not_exists, not_and]
    exact fun u hu z hz huz ↦
      hu (h ⟨-(z - 1), J.neg_mem ((hT z).1 hz), by linear_combination -huz⟩)
  obtain ⟨q, hq, -, hqS⟩ := Ideal.exists_le_prime_disjoint _ _ h0
  rw [Set.disjoint_left] at hqS
  refine ⟨q, fun x hx ↦ not_not.1 fun hxp ↦ hqS hx (Submonoid.mem_sup_left hxp), hq, fun h1 ↦ ?_⟩
  obtain ⟨c, hc, j, hj, hcj⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 h1)
  refine hqS hc (Submonoid.mem_sup_right ((hT c).2 ?_))
  rw [show c - 1 = -j by linear_combination hcj]
  exact J.neg_mem hj

/-- If `V(J)` is stable under generalization, then `J` lies in the radical of `purifyIdeal J`. -/
theorem le_radical_purifyIdeal {R : Type*} [CommRing R] (J : Ideal R)
    (hgen : StableUnderGeneralization (zeroLocus (J : Set R))) :
    J ≤ (purifyIdeal J).radical := by
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun p ⟨hp, _⟩ ↦ ?_
  obtain ⟨q, hqp, hq, hqJ⟩ := exists_isPrime_le_sup_ne_top hp
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hqJ
  rw [sup_le_iff] at hle
  have hspec : (⟨q, hq⟩ : PrimeSpectrum R) ⤳ ⟨m, hm.isPrime⟩ :=
    (PrimeSpectrum.le_iff_specializes _ _).1 hle.1
  exact (show J ≤ q from hgen hspec hle.2).trans hqp

/-- A closed subset of `Spec R` that is stable under generalization is `V(I)` for a pure ideal
`I`. -/
theorem exists_pure_zeroLocus_eq {R : Type*} [CommRing R] (Z : Set (PrimeSpectrum R))
    (hclosed : IsClosed Z) (hgen : StableUnderGeneralization Z) :
    ∃ I : Ideal R, I.Pure ∧ zeroLocus (I : Set R) = Z := by
  have hZ : zeroLocus ((vanishingIdeal Z : Ideal R) : Set R) = Z := by
    rw [zeroLocus_vanishingIdeal_eq_closure, hclosed.closure_eq]
  have hge := le_radical_purifyIdeal _ (hZ.symm ▸ hgen)
  have hle := (Ideal.radical_mono (purifyIdeal_le (vanishingIdeal Z))).trans_eq
    (isRadical_vanishingIdeal Z).radical
  exact ⟨_, purifyIdeal_pure_of_le_radical _ hge, by
    rw [← zeroLocus_radical, le_antisymm hle hge, hZ]⟩
