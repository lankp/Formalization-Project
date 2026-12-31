/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/QuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.ZariskisMainTheorem
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteAlgebra

/-!
# The completed base change at a prime where the map is quasi-finite

## Main results

* `AdicCompletion.exists_isIdempotentElem_nonempty_algEquiv_prod_quotient`: let `R` be Noetherian
  and `S` of finite type over `R`, quasi-finite at a prime `q` over `p`. Then the completion `S_q^∧`
  is a direct factor of `S ⊗[R] Rₚ^∧`.

## References

* [StackProject 07NC](https://stacks.math.columbia.edu/tag/07NC), Lemma 10.126.4.
* [StackProject 07N9](https://stacks.math.columbia.edu/tag/07N9), Lemma 10.97.7.
* [StackProject 00QB](https://stacks.math.columbia.edu/tag/00QB), Lemma 10.123.14.

## Tags

adic completion, quasi-finite, local ring, base change, idempotent, product decomposition
-/

@[expose] public section

section Map

variable {A : Type*} [CommRing A] {R₁ R₂ : Type*} [CommRing R₁] [Algebra A R₁] [CommRing R₂]
  [Algebra A R₂] {I₁ : Ideal R₁} {I₂ : Ideal R₂}

/-- The map `R₁ ⧸ I₁ⁿ → R₂ ⧸ I₂ⁿ` induced by an algebra map `e` with `e(I₁) ⊆ I₂`. -/
private abbrev Ideal.quotientPowMapₐ (e : R₁ →ₐ[A] R₂) (h : I₁ ≤ I₂.comap e) (n : ℕ) :
    R₁ ⧸ I₁ ^ n →ₐ[A] R₂ ⧸ I₂ ^ n :=
  Ideal.quotientMapₐ (I₂ ^ n) e ((Ideal.pow_right_mono h n).trans (Ideal.le_comap_pow _ n))

private lemma Ideal.factorₐ_comp_quotientPowMapₐ (e : R₁ →ₐ[A] R₂) (h : I₁ ≤ I₂.comap e) {m n : ℕ}
    (hmn : m ≤ n) :
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hmn)).comp ((Ideal.quotientPowMapₐ e h n).comp
      ((AdicCompletion.evalₐ I₁ n).restrictScalars A)) =
      (Ideal.quotientPowMapₐ e h m).comp ((AdicCompletion.evalₐ I₁ m).restrictScalars A) :=
  AlgHom.ext fun x ↦ by
    have := AdicCompletion.factorPow_evalₐ I₁ hmn x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I₁ n x)
    simp [← this, ← hy]

/-- The map of adic completions induced by an algebra map `e` with `e(I₁) ⊆ I₂`. -/
private noncomputable def AdicCompletion.mapₐ (e : R₁ →ₐ[A] R₂) (h : I₁ ≤ I₂.comap e) :
    AdicCompletion I₁ R₁ →ₐ[A] AdicCompletion I₂ R₂ :=
  AdicCompletion.liftAlgHom I₂ _ (Ideal.factorₐ_comp_quotientPowMapₐ e h)

@[simp]
private lemma AdicCompletion.evalₐ_mapₐ (e : R₁ →ₐ[A] R₂) (h : I₁ ≤ I₂.comap e) (n : ℕ)
    (x : AdicCompletion I₁ R₁) :
    AdicCompletion.evalₐ I₂ n (AdicCompletion.mapₐ e h x) =
      Ideal.quotientPowMapₐ e h n (AdicCompletion.evalₐ I₁ n x) :=
  AdicCompletion.evalₐ_liftAlgHom _ _ (Ideal.factorₐ_comp_quotientPowMapₐ e h) n x

private lemma AdicCompletion.mapₐ_comp (e : R₁ →ₐ[A] R₂) (h : I₁ ≤ I₂.comap e) (e' : R₂ →ₐ[A] R₁)
    (h' : I₂ ≤ I₁.comap e') (he : e'.comp e = AlgHom.id A R₁) :
    (AdicCompletion.mapₐ e' h').comp (AdicCompletion.mapₐ e h) = AlgHom.id A _ :=
  AlgHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I₁ n x)
    simpa [← hy] using congr(Ideal.Quotient.mk (I₁ ^ n) ($he y))

/-- Adic completions are transported along an isomorphism of the base rings matching the ideals. -/
theorem AdicCompletion.nonempty_algEquiv_of_algEquiv {A : Type*} [CommRing A]
    {R₁ : Type*} [CommRing R₁] [Algebra A R₁] {R₂ : Type*} [CommRing R₂] [Algebra A R₂]
    (e : R₁ ≃ₐ[A] R₂) (I₁ : Ideal R₁) (I₂ : Ideal R₂) (h : I₂ = Ideal.map (e : R₁ →+* R₂) I₁) :
    Nonempty (AdicCompletion I₁ R₁ ≃ₐ[A] AdicCompletion I₂ R₂) := by
  have h₁ : I₁ ≤ I₂.comap e.toAlgHom := h ▸ Ideal.le_comap_map
  have h₂ : I₂ ≤ I₁.comap e.symm.toAlgHom := h ▸ Ideal.map_le_iff_le_comap.2 fun x hx ↦ by
    simpa using hx
  exact ⟨.ofAlgHom (AdicCompletion.mapₐ _ h₁) (AdicCompletion.mapₐ _ h₂)
    (AdicCompletion.mapₐ_comp _ _ _ _ (by ext; simp))
    (AdicCompletion.mapₐ_comp _ _ _ _ (by ext; simp))⟩

end Map

namespace DCAG.AdicCompletion.QuasiFiniteFactor

open TensorProduct IsLocalRing

/-- The two-factor decomposition of a commutative ring attached to an idempotent element, with the
factor complementary to `T ⧸ (e)` identified with a given algebra `A`. -/
private theorem nonempty_algEquiv_prod_quotient_of_nonempty_algEquiv_quotient {S : Type*}
    [CommRing S] {T : Type*} [CommRing T] [Algebra S T] {A : Type*} [CommRing A] [Algebra S A]
    {e : T} (he : IsIdempotentElem e)
    (h : Nonempty ((T ⧸ Ideal.span {1 - e}) ≃ₐ[S] A)) :
    Nonempty (T ≃ₐ[S] A × (T ⧸ Ideal.span {e})) :=
  h.elim fun h ↦ ⟨(AlgEquiv.prodQuotientOfIsIdempotentElem S he.one_sub he (by ring)
    (by rw [sub_mul, one_mul, he, sub_self])).trans (h.prodCongr (AlgEquiv.refl))⟩

/-- A factor of a product of algebras is the quotient of the product by the idempotent
`1 - Pi.single j 1`. -/
private theorem nonempty_algEquiv_quotient_span_one_sub_single {ι : Type*} [DecidableEq ι]
    {B : Type*} [CommRing B] (X : ι → Type*) [∀ i, CommRing (X i)] [∀ i, Algebra B (X i)] (j : ι) :
    Nonempty ((((i : ι) → X i) ⧸ Ideal.span {1 - Pi.single j (1 : X j)}) ≃ₐ[B] X j) := by
  have hsurj : Function.Surjective (Pi.evalAlgHom B X j) := fun a ↦ ⟨Pi.single j a, by simp⟩
  have hker : RingHom.ker (Pi.evalAlgHom B X j).toRingHom
      = Ideal.span {1 - Pi.single j (1 : X j)} := by
    apply le_antisymm
    · intro z hz
      rw [Ideal.mem_span_singleton']
      refine ⟨z, ?_⟩
      funext i
      by_cases h : i = j
      · subst h; simp [RingHom.mem_ker] at hz ⊢; simp [hz]
      · simp [h]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      simp [RingHom.mem_ker]
  exact ⟨(Ideal.quotientEquivAlgOfEq B hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)⟩

/-- For `S'` finite over the Noetherian ring `R` and `q'` a prime of `S'` over `p`, the completion
of the local ring `S'_{q'}` is the factor of `S' ⊗[R] Rₚ^∧` cut out by an idempotent. -/
private theorem exists_isIdempotentElem_nonempty_algEquiv_quotient_of_finite {R S' : Type*}
    [CommRing R] [CommRing S'] [Algebra R S'] [IsNoetherianRing R] [Module.Finite R S']
    (p : Ideal R) [p.IsPrime] (q' : Ideal S') [q'.IsPrime] [q'.LiesOver p]
    (Rp : Type*) [CommRing Rp] [Algebra R Rp] [IsLocalization.AtPrime Rp p] [IsLocalRing Rp]
    (Sq' : Type*) [CommRing Sq'] [Algebra S' Sq'] [IsLocalization.AtPrime Sq' q']
    [IsLocalRing Sq'] :
    ∃ ε : S' ⊗[R] AdicCompletion (maximalIdeal Rp) Rp, IsIdempotentElem ε ∧
      Nonempty (((S' ⊗[R] AdicCompletion (maximalIdeal Rp) Rp) ⧸ Ideal.span {1 - ε}) ≃ₐ[S']
        AdicCompletion (maximalIdeal Sq') Sq') := by
  classical
  obtain ⟨Φ⟩ := AdicCompletion.nonempty_algEquiv_pi_primesOver (S := S') p Rp
    (fun x ↦ Localization.AtPrime x.1)
  set x₀ : p.primesOver S' := ⟨q', ‹q'.IsPrime›, ‹q'.LiesOver p›⟩ with hx₀
  set E : (∀ x : p.primesOver S', AdicCompletion (maximalIdeal (Localization.AtPrime x.1))
      (Localization.AtPrime x.1)) := Pi.single x₀ 1 with hE
  have hEid : IsIdempotentElem E := by
    change E * E = E
    funext i
    by_cases h : i = x₀
    · rw [h]; simp [hE]
    · simp [hE, h]
  refine ⟨Φ.symm E, hEid.map Φ.symm, ?_⟩
  · obtain ⟨Ψ⟩ := nonempty_algEquiv_quotient_span_one_sub_single (B := S')
      (fun x : p.primesOver S' ↦ AdicCompletion (maximalIdeal (Localization.AtPrime x.1))
        (Localization.AtPrime x.1)) x₀
    obtain ⟨T⟩ := AdicCompletion.nonempty_algEquiv_of_algEquiv
      (IsLocalization.algEquiv q'.primeCompl (Localization.AtPrime q') Sq')
      (maximalIdeal (Localization.AtPrime q')) (maximalIdeal Sq')
      (IsLocalRing.map_ringEquiv_maximalIdeal
        (IsLocalization.algEquiv q'.primeCompl (Localization.AtPrime q') Sq').toRingEquiv).symm
    refine ⟨((Ideal.quotientEquivAlg _ _ Φ ?_).trans Ψ).trans T⟩
    rw [Ideal.map_span]
    simp [hE]

/-- Let `S' ⊆ S` be a subalgebra and `g ∈ S'` an element outside a prime `q` of `S` such that every
element of `S` lies in `S'` after multiplication by a power of `g`. Then the local ring of `S` at
`q` is also the local ring of `S'` at `q' = q ∩ S'`. -/
private theorem isLocalization_atPrime_comap {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (q : Ideal S) [hq : q.IsPrime] (Sq : Type*) [CommRing Sq] [Algebra S Sq]
    [IsLocalization.AtPrime Sq q] (S' : Subalgebra R S) (g : S') (hg : (g : S) ∉ q)
    (hmem : ∀ y : S, ∃ n : ℕ, (g : S) ^ n * y ∈ S') :
    IsLocalization.AtPrime Sq (q.comap S'.val.toRingHom) := by
  have hmap (a : S') : algebraMap S' Sq a = algebraMap S Sq (a : S) := rfl
  -- Every element outside `q` has a multiple in `S'` outside `q`.
  have hden (c : q.primeCompl) : ∃ (n : ℕ) (d : (q.comap S'.val.toRingHom).primeCompl),
      ((d : S') : S) = (g : S) ^ n * c := by
    obtain ⟨n, hn⟩ := hmem c
    exact ⟨n, ⟨⟨_, hn⟩, fun h ↦ (hq.mem_or_mem h).elim (hg <| hq.mem_of_pow_mem n ·) c.2⟩, rfl⟩
  refine ⟨⟨fun y ↦ IsLocalization.map_units Sq (⟨(y : S), y.2⟩ : q.primeCompl), fun z ↦ ?_,
    fun {x y} h ↦ ?_⟩⟩
  · obtain ⟨⟨y, s⟩, hys⟩ := IsLocalization.surj q.primeCompl z
    obtain ⟨m, d, hd⟩ := hden s
    obtain ⟨n, hn⟩ := hmem ((g : S) ^ m * y)
    refine ⟨⟨⟨_, hn⟩, ⟨g, hg⟩ ^ n * d⟩, ?_⟩
    simp only [hmap, SubmonoidClass.coe_pow, MulMemClass.coe_mul, hd, map_mul,
      ← hys]
    ring
  · obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := q.primeCompl) h
    obtain ⟨n, d, hd⟩ := hden c
    have hc : (c : S) * x = c * y := hc
    exact ⟨d, Subtype.ext (by simp only [MulMemClass.coe_mul, hd, mul_assoc, hc])⟩

/-- An element outside a prime `q` becomes a unit in the completion of the local ring at `q`. -/
private theorem isUnit_algebraMap_adicCompletion_of_notMem {S : Type*} [CommRing S]
    (q : Ideal S) [q.IsPrime] (Sq : Type*) [CommRing Sq] [Algebra S Sq]
    [IsLocalization.AtPrime Sq q] [IsLocalRing Sq] {y : S} (hy : y ∉ q) :
    IsUnit (algebraMap S (AdicCompletion (maximalIdeal Sq) Sq) y) := by
  rw [IsScalarTower.algebraMap_apply S Sq (AdicCompletion (maximalIdeal Sq) Sq)]
  exact (IsLocalization.map_units Sq (⟨y, hy⟩ : q.primeCompl)).map _

section Subalgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {Λ : Type*} [CommRing Λ]
  [Algebra R Λ] {S' : Subalgebra R S} {C : Type*} [CommRing C] [Algebra R C] [Algebra S C]
  [IsScalarTower R S C]

/-- Let `S' ⊆ S` be a subalgebra and `g ∈ S'` such that every element of `S` lies in `S'` after
multiplication by a power of `g`. Then the same holds for `S' ⊗ Λ → S ⊗ Λ`. -/
private lemma exists_pow_mul_eq_map {g : S'} (hmem : ∀ y : S, ∃ n : ℕ, (g : S) ^ n * y ∈ S')
    (t : S ⊗[R] Λ) : ∃ (n : ℕ) (z : S' ⊗[R] Λ),
      Algebra.TensorProduct.map (Algebra.ofId S' S) (AlgHom.id R Λ) (g ⊗ₜ 1) ^ n * t =
        Algebra.TensorProduct.map (Algebra.ofId S' S) (AlgHom.id R Λ) z := by
  induction t using TensorProduct.inductionOn with
  | tmul y x =>
    obtain ⟨n, hn⟩ := hmem y
    exact ⟨n, ⟨_, hn⟩ ⊗ₜ x, by simp [Algebra.TensorProduct.tmul_pow]⟩
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨n₁, z₁, h₁⟩ := h₁
    obtain ⟨n₂, z₂, h₂⟩ := h₂
    exact ⟨n₁ + n₂, (g ⊗ₜ 1) ^ n₂ * z₁ + (g ⊗ₜ 1) ^ n₁ * z₂, by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← h₁, ← h₂]; ring⟩

/-- Let `S' ⊆ S` be a subalgebra and `g ∈ S'` such that every element of `S` lies in `S'` after
multiplication by a power of `g`. Let `C` be an `S`-algebra in which `g` is a unit. If `C` is the
quotient of `S' ⊗ Λ` by an ideal `I`, then `C` is the quotient of `S ⊗ Λ` by the extension of
`I`. -/
private theorem exists_algHom_surjective_ker_eq_map {g : S'} (hg : IsUnit (algebraMap S C g))
    (hmem : ∀ y : S, ∃ n : ℕ, (g : S) ^ n * y ∈ S') (f' : S' ⊗[R] Λ →ₐ[S'] C)
    (hf' : Function.Surjective f') :
    ∃ f : S ⊗[R] Λ →ₐ[S] C, Function.Surjective f ∧ RingHom.ker f =
      (RingHom.ker f').map (Algebra.TensorProduct.map (Algebra.ofId S' S) (AlgHom.id R Λ)) := by
  set ψ := Algebra.TensorProduct.map (Algebra.ofId S' S) (AlgHom.id R Λ)
  let f : S ⊗[R] Λ →ₐ[S] C := Algebra.TensorProduct.lift (Algebra.ofId S C)
    ((f'.restrictScalars R).comp Algebra.TensorProduct.includeRight) fun _ _ ↦ Commute.all _ _
  have hf (z) : f (ψ z) = f' z := by
    have : (f.restrictScalars S').comp ψ = f' := by
      ext x
      change f (ψ (1 ⊗ₜ x)) = f' (1 ⊗ₜ x)
      simp [f, ψ]
    exact congr($this z)
  refine ⟨f, fun c ↦ let ⟨z, hz⟩ := hf' c; ⟨ψ z, (hf z).trans hz⟩, le_antisymm (fun t ht ↦ ?_) ?_⟩
  · obtain ⟨n, z, hz⟩ := exists_pow_mul_eq_map hmem t
    have hg' : f' (g ⊗ₜ 1) = algebraMap S C g := by
      rw [← hf]; simp [f, ψ, ← Algebra.TensorProduct.one_def]
    obtain ⟨v, hv⟩ := hf' ↑hg.unit⁻¹
    -- `g ⊗ 1` is a unit modulo the extension of the kernel.
    set I := (RingHom.ker f').map ψ
    have hmk {z} (h : f' z = 0) : Ideal.Quotient.mk I (ψ z) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ h)
    have hu : IsUnit (Ideal.Quotient.mk I (ψ (g ⊗ₜ 1))) := by
      refine .of_mul_eq_one (Ideal.Quotient.mk I (ψ v)) (sub_eq_zero.1 ?_)
      have : f' (g ⊗ₜ 1 * v - 1) = 0 := by simp [hg', hv]
      simpa using hmk this
    have ht : f t = 0 := ht
    refine Ideal.Quotient.eq_zero_iff_mem.1 ((hu.pow n).mul_right_eq_zero.1 ?_)
    rw [← map_pow, ← map_mul, hz]
    exact hmk (by rw [← hf, ← hz, map_mul, ht, mul_zero])
  · exact Ideal.map_le_iff_le_comap.2 fun z hz ↦ (hf z).trans hz

end Subalgebra

/-- Let `S' ⊆ S` be a subalgebra and `g ∈ S'` outside `q` such that a power of `g` carries each
element of `S` into `S'`. If an idempotent `ε` of `S' ⊗[R] Λ` cuts out the completion of `S'` at
`q ∩ S'`, then its image in `S ⊗[R] Λ` cuts out `S_q^∧`. -/
private theorem exists_isIdempotentElem_nonempty_algEquiv_quotient_of_exists_pow_smul_mem
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (q : Ideal S) [q.IsPrime]
    (Sq : Type*) [CommRing Sq] [Algebra S Sq] [IsLocalization.AtPrime Sq q] [IsLocalRing Sq]
    (Λ : Type*) [CommRing Λ] [Algebra R Λ] (S' : Subalgebra R S) (g : S') (hg : (g : S) ∉ q)
    (hmem : ∀ y : S, ∃ n : ℕ, (g : S) ^ n * y ∈ S')
    (ε : S' ⊗[R] Λ) (hε : IsIdempotentElem ε)
    (hA : Nonempty (((S' ⊗[R] Λ) ⧸ Ideal.span {1 - ε}) ≃ₐ[S']
      AdicCompletion (maximalIdeal Sq) Sq)) :
    ∃ e : S ⊗[R] Λ, IsIdempotentElem e ∧
      Nonempty (((S ⊗[R] Λ) ⧸ Ideal.span {1 - e}) ≃ₐ[S]
        AdicCompletion (maximalIdeal Sq) Sq) := by
  obtain ⟨Φ⟩ := hA
  let _ : Algebra R (AdicCompletion (maximalIdeal Sq) Sq) :=
    ((algebraMap S (AdicCompletion (maximalIdeal Sq) Sq)).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S (AdicCompletion (maximalIdeal Sq) Sq) := .of_algebraMap_eq fun _ ↦ rfl
  let f' := Φ.toAlgHom.comp (Ideal.Quotient.mkₐ S' (Ideal.span {1 - ε}))
  have hker : RingHom.ker f' = Ideal.span {1 - ε} := by
    ext z
    exact (map_eq_zero_iff Φ Φ.injective).trans Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨f, hf, hkerf⟩ := exists_algHom_surjective_ker_eq_map
    (isUnit_algebraMap_adicCompletion_of_notMem q Sq hg) hmem f'
    (Φ.surjective.comp Ideal.Quotient.mk_surjective)
  refine ⟨Algebra.TensorProduct.map (Algebra.ofId S' S) (AlgHom.id R Λ) ε, hε.map _,
    ⟨(Ideal.quotientEquivAlgOfEq S ?_).trans (Ideal.quotientKerAlgEquivOfSurjective hf)⟩⟩
  rw [hkerf, hker, Ideal.map_span, Set.image_singleton, map_sub, map_one]

/-- The completion `S_q^∧` is cut out of the base change `S ⊗[R] Rₚ^∧` by an idempotent: there is
an idempotent `e` with `(S ⊗[R] Rₚ^∧) ⧸ (1 - e) = S_q^∧` as `S`-algebras. -/
private theorem exists_isIdempotentElem_nonempty_algEquiv_quotient_adicCompletion
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing R]
    [Algebra.FiniteType R S] (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    [q.LiesOver p] [Algebra.QuasiFiniteAt R q]
    (Rp : Type*) [CommRing Rp] [Algebra R Rp] [IsLocalization.AtPrime Rp p] [IsLocalRing Rp]
    (Sq : Type*) [CommRing Sq] [Algebra S Sq] [IsLocalization.AtPrime Sq q] [IsLocalRing Sq] :
    ∃ e : S ⊗[R] AdicCompletion (maximalIdeal Rp) Rp, IsIdempotentElem e ∧
      Nonempty (((S ⊗[R] AdicCompletion (maximalIdeal Rp) Rp) ⧸ Ideal.span {1 - e}) ≃ₐ[S]
        AdicCompletion (maximalIdeal Sq) Sq) := by
  obtain ⟨S', hFG, g, hg, hbij⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := R) q
  have : Module.Finite R S' := Module.Finite.iff_fg.2 hFG
  have hq'p : (q.comap S'.val.toRingHom).IsPrime := Ideal.comap_isPrime _ _
  have hcomp : (S'.val.toRingHom).comp (algebraMap R S') = algebraMap R S := by ext r; simp
  have : (q.comap S'.val.toRingHom).LiesOver p :=
    ⟨by rw [Ideal.under_def, Ideal.comap_comap, hcomp]; exact ‹q.LiesOver p›.over⟩
  have hmem : ∀ y : S, ∃ n : ℕ, (g : S) ^ n * y ∈ S' := by
    intro y
    obtain ⟨b, m, hb⟩ := Localization.awayMap_surjective_iff.1 hbij.2 y
    exact ⟨m, hb ▸ b.2⟩
  have := isLocalization_atPrime_comap q Sq S' g hg hmem
  obtain ⟨ε, hε, hA⟩ :=
    exists_isIdempotentElem_nonempty_algEquiv_quotient_of_finite (S' := S')
      p (q.comap S'.val.toRingHom) Rp Sq
  exact exists_isIdempotentElem_nonempty_algEquiv_quotient_of_exists_pow_smul_mem q Sq
    (AdicCompletion (maximalIdeal Rp) Rp) S' g hg hmem ε hε hA

/-- Let `R` be a Noetherian ring and `S` an `R`-algebra of finite type, quasi-finite at a prime `q`
over `p`. Then there is an idempotent `e` with `S ⊗[R] Rₚ^∧ = S_q^∧ × (S ⊗[R] Rₚ^∧) ⧸ (e)` as
`S`-algebras. -/
@[stacks 07NC]
theorem _root_.AdicCompletion.exists_isIdempotentElem_nonempty_algEquiv_prod_quotient
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing R]
    [Algebra.FiniteType R S] (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    [q.LiesOver p] [Algebra.QuasiFiniteAt R q]
    (Rp : Type*) [CommRing Rp] [Algebra R Rp] [IsLocalization.AtPrime Rp p] [IsLocalRing Rp]
    (Sq : Type*) [CommRing Sq] [Algebra S Sq] [IsLocalization.AtPrime Sq q] [IsLocalRing Sq] :
    ∃ e : S ⊗[R] AdicCompletion (maximalIdeal Rp) Rp, IsIdempotentElem e ∧
      Nonempty (S ⊗[R] AdicCompletion (maximalIdeal Rp) Rp ≃ₐ[S]
        AdicCompletion (maximalIdeal Sq) Sq ×
          ((S ⊗[R] AdicCompletion (maximalIdeal Rp) Rp) ⧸ Ideal.span {e})) := by
  obtain ⟨e, he, h⟩ :=
    exists_isIdempotentElem_nonempty_algEquiv_quotient_adicCompletion p q Rp Sq
  exact ⟨e, he, nonempty_algEquiv_prod_quotient_of_nonempty_algEquiv_quotient he h⟩

end DCAG.AdicCompletion.QuasiFiniteFactor
