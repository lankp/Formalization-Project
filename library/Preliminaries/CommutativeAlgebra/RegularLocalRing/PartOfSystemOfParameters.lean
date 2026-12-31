/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParameters

/-!
# Parts of regular systems of parameters

Let `S` be a Noetherian local ring and `a` a nonzerodivisor in its maximal ideal such that $S/aS$ is
a localization of a polynomial ring over a regular ring at a prime ideal which contains some of the
variables.  Then `S` is regular, and `a` together with lifts of these variables is a part of a
regular system of parameters.

## Main results

* `isPartOfRegularSystemOfParameters_iff`: the definition in terms of elements of the ring.
* `IsPartOfRegularSystemOfParameters.exists_isRegularSystemOfParameters`: a part of a regular system
  of parameters extends to a regular system of parameters.
* `isRegularLocalRing_and_isPartOfRegularSystemOfParameters_cons`.

## Tags

regular local ring, regular system of parameters, cotangent space
-/

public section

open IsLocalRing

/-- Elements $y_1, \dots, y_n$ of the maximal ideal $\mathfrak{m}$ of a local ring are a part of a
regular system of parameters if and only if $\sum b_i y_i \in \mathfrak{m}^2$ implies
$b_i \in \mathfrak{m}$ for all `i`. -/
theorem isPartOfRegularSystemOfParameters_iff {S : Type*} [CommRing S] [IsLocalRing S] {n : ℕ}
    (y : Fin n → maximalIdeal S) : IsPartOfRegularSystemOfParameters y ↔
      ∀ b : Fin n → S, ∑ i, b i * y i ∈ maximalIdeal S ^ 2 → ∀ i, b i ∈ maximalIdeal S := by
  have h (b : Fin n → S) : ∑ i, residue S (b i) • (maximalIdeal S).toCotangent (y i) = 0 ↔
      ∑ i, b i * y i ∈ maximalIdeal S ^ 2 := by
    have e : ∑ i, residue S (b i) • (maximalIdeal S).toCotangent (y i) =
        (maximalIdeal S).toCotangent (∑ i, b i • y i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ ((maximalIdeal S).toCotangent.map_smul (b i) (y i)).symm
    rw [e, Ideal.toCotangent_eq_zero]
    simp
  rw [IsPartOfRegularSystemOfParameters, Fintype.linearIndependent_iff]
  refine ⟨fun H b hb i ↦ (residue_eq_zero_iff _).1 (H _ ((h b).2 hb) i), fun H g hg i ↦ ?_⟩
  choose b hb using fun i ↦ residue_surjective (R := S) (g i)
  obtain rfl : (fun i ↦ residue S (b i)) = g := funext hb
  exact (residue_eq_zero_iff _).2 (H b ((h b).1 hg) i)

/-- A permutation of a regular system of parameters is a regular system of parameters. -/
theorem IsRegularSystemOfParameters.comp_equiv {S : Type*} [CommRing S] [IsLocalRing S] {n : ℕ}
    {x : Fin n → maximalIdeal S} (h : IsRegularSystemOfParameters x) (e : Fin n ≃ Fin n) :
    IsRegularSystemOfParameters (x ∘ e) :=
  ⟨h.1.comp e e.injective, (congrArg _ (e.surjective.range_comp fun i ↦
    (maximalIdeal S).toCotangent (x i))).trans h.2⟩

/-- A regular system of parameters of a Noetherian local ring generates the maximal ideal. -/
theorem IsRegularSystemOfParameters.span_range_eq_maximalIdeal {S : Type*} [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] {n : ℕ} {x : Fin n → maximalIdeal S}
    (h : IsRegularSystemOfParameters x) :
    Ideal.span (Set.range fun i ↦ (x i : S)) = maximalIdeal S := by
  have h1 := (CotangentSpace.span_image_eq_top_iff (s := Set.range x)).1 (by
    rw [← Set.range_comp]
    exact h.2)
  have h2 := congrArg (Submodule.map (maximalIdeal S).subtype) h1
  rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h2

/-- A part of a regular system of parameters of a Noetherian local ring extends to a regular system
of parameters. -/
theorem IsPartOfRegularSystemOfParameters.exists_isRegularSystemOfParameters {S : Type*}
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] {n : ℕ} {z : Fin n → maximalIdeal S}
    (h : IsPartOfRegularSystemOfParameters z) :
    ∃ (m : ℕ) (x : Fin (n + m) → maximalIdeal S), IsRegularSystemOfParameters x ∧
      ∀ i, x (Fin.castAdd m i) = z i := by
  let W := Submodule.span (ResidueField S) (Set.range fun i ↦ (maximalIdeal S).toCotangent (z i))
  let c := Module.finBasis (ResidueField S) (CotangentSpace S ⧸ W)
  let b := (Module.Basis.span h).sumQuot c
  choose l hl using (maximalIdeal S).toCotangent_surjective
  let x : Fin (n + _) → maximalIdeal S := Fin.addCases z fun j ↦ l (b (.inr j))
  have hx : (fun i ↦ (maximalIdeal S).toCotangent (x i)) = b.reindex finSumFinEquiv := by
    funext i
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · simpa [x, b] using (congrArg Subtype.val (Module.Basis.span_apply h i)).symm
    · simp [x, hl]
  exact ⟨_, x, ⟨hx ▸ Module.Basis.linearIndependent _, hx ▸ Module.Basis.span_eq _⟩,
    fun i ↦ Fin.addCases_left i⟩

/-- If the image of a polynomial `p` in the localization at the prime ideal `P` lies in the square
of the maximal ideal, then the partial derivatives of `p` lie in `P`. -/
private theorem pderiv_mem_of_algebraMap_mem_sq {κ : Type*} [CommRing κ] {ι : Type*}
    (P : Ideal (MvPolynomial ι κ)) [P.IsPrime] {p : MvPolynomial ι κ}
    (hp : algebraMap _ (Localization.AtPrime P) p ∈ maximalIdeal (Localization.AtPrime P) ^ 2)
    (j : ι) : MvPolynomial.pderiv j p ∈ P := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at hp
  obtain ⟨s, hs, h⟩ := hp
  have h2 (x : MvPolynomial ι κ) (hx : x ∈ P ^ 2) : MvPolynomial.pderiv j x ∈ P := by
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) fun a b ha hb ↦ ?_
    · rw [Derivation.leibniz]
      exact P.add_mem (P.mul_mem_right _ ha) (P.mul_mem_right _ hb)
    · rw [map_add]
      exact P.add_mem ha hb
  have h3 := h2 _ h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h3
  have hpP : p ∈ P := ((inferInstance : P.IsPrime).mem_or_mem
    (Ideal.pow_le_self two_ne_zero h)).resolve_left hs
  exact ((inferInstance : P.IsPrime).mem_or_mem
    ((P.add_mem_iff_left (P.mul_mem_right _ hpP)).1 h3)).resolve_left hs

/-- Distinct variables which lie in a prime ideal `P` of a polynomial ring are a part of a regular
system of parameters of the local ring at `P`: if $\sum b_i X_i$ lies in the square of the
maximal ideal, then all $b_i$ lie in the maximal ideal. -/
private theorem mem_maximalIdeal_of_sum_mul_X_mem_sq {κ : Type*} [CommRing κ] {ι : Type*} {n : ℕ}
    {σ : Fin n → ι} (hσ : Function.Injective σ) (P : Ideal (MvPolynomial ι κ)) [P.IsPrime]
    (hP : ∀ i, MvPolynomial.X (σ i) ∈ P) (b : Fin n → Localization.AtPrime P)
    (hb : ∑ i, b i * algebraMap (MvPolynomial ι κ) (Localization.AtPrime P)
      (MvPolynomial.X (σ i)) ∈ maximalIdeal (Localization.AtPrime P) ^ 2) (i : Fin n) :
    b i ∈ maximalIdeal (Localization.AtPrime P) := by
  classical
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite P.primeCompl b
  choose c hc using hs
  have h1 : algebraMap _ (Localization.AtPrime P) (∑ i, c i * MvPolynomial.X (σ i)) ∈
      maximalIdeal (Localization.AtPrime P) ^ 2 := by
    convert Ideal.mul_mem_left _ (algebraMap _ (Localization.AtPrime P) s.1) hb using 1
    simp only [map_sum, map_mul, hc, Finset.mul_sum, Algebra.smul_def, mul_assoc]
  have h2 := pderiv_mem_of_algebraMap_mem_sq P h1 (σ i)
  have h3 : MvPolynomial.pderiv (σ i) (∑ k, c k * MvPolynomial.X (σ k)) =
      ∑ k, MvPolynomial.X (σ k) * MvPolynomial.pderiv (σ i) (c k) + c i := by
    simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, hσ.eq_iff,
      Finset.sum_add_distrib, add_comm]
  rw [h3, P.add_mem_iff_right (P.sum_mem fun k _ ↦ P.mul_mem_right _ (hP k))] at h2
  have h4 := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P _).2 h2
  rw [hc, Algebra.smul_def] at h4
  exact ((maximalIdeal.isMaximal _).isPrime.mem_or_mem h4).resolve_left
    fun h ↦ s.2 ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).1 h)

/-- If an element `a` of the square of the maximal ideal of a Noetherian local ring is divided out,
then the number of generators of the maximal ideal does not drop. -/
private theorem spanFinrank_maximalIdeal_le_of_mem_sq {S T : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] [CommRing T] [IsLocalRing T] [IsNoetherianRing T] {a : S}
    (h2 : a ∈ maximalIdeal S ^ 2) (f : S →+* T) (hf : Function.Surjective f)
    (hker : RingHom.ker f = Ideal.span {a}) :
    (maximalIdeal S).spanFinrank ≤ (maximalIdeal T).spanFinrank := by
  have hm : (maximalIdeal T).comap f = maximalIdeal S :=
    have := Ideal.comap_isMaximal_of_surjective f hf (K := maximalIdeal T)
    eq_maximalIdeal this
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal T))
  choose g hg using hf
  have hle : maximalIdeal S ≤ Ideal.span (g '' s) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal S)
      (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson ⊥) fun x hx ↦ ?_
    have hN : (Ideal.span (g '' s)).map f = maximalIdeal T := by
      rw [Ideal.map_span, ← Set.image_comp, show f ∘ g = id from funext hg, Set.image_id]
      exact hspan
    rw [← hm, ← hN, Ideal.comap_map_of_surjective f fun y ↦ ⟨_, hg y⟩,
      ← RingHom.ker_eq_comap_bot, hker] at hx
    refine (sup_le_sup_left ?_ (Ideal.span (g '' s)) :) hx
    rwa [Ideal.span_singleton_le_iff_mem, smul_eq_mul, ← pow_two]
  have hge : Ideal.span (g '' s) ≤ maximalIdeal S := by
    rw [Ideal.span_le, ← hm]
    rintro _ ⟨b, hb, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, hg, ← hspan]
    exact Submodule.subset_span hb
  rw [hle.antisymm hge, ← hs]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (s.finite_toSet.image g)).trans ?_
  exact (Set.ncard_image_le s.finite_toSet).trans (Set.ncard_coe_finset s).le

/-- If `S` is a Noetherian local ring and `a` a nonzerodivisor in its maximal ideal such that $S/aS$
is regular, then `S` is regular and `a` does not lie in the square of the maximal ideal.  The
quotient is given as the target of a surjection with kernel $aS$. -/
theorem isRegularLocalRing_and_notMem_maximalIdeal_sq_of_surjective {S T : Type*} [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [CommRing T] [IsRegularLocalRing T] {a : S}
    (ha : a ∈ maximalIdeal S) (ha' : a ∈ nonZeroDivisors S) (f : S →+* T)
    (hf : Function.Surjective f) (hker : RingHom.ker f = Ideal.span {a}) :
    IsRegularLocalRing S ∧ a ∉ maximalIdeal S ^ 2 := by
  let e : (S ⧸ Ideal.span {a}) ≃+* T :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hf)
  have h5 := isRegularLocalRing_of_quotient_span_singleton S a ha' (.of_ringEquiv e.symm)
  refine ⟨h5, fun h2 ↦ ?_⟩
  have h6 := Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors ha'
    (maximalIdeal_height_eq_ringKrullDim (R := S)) ha
  rw [ringKrullDim_eq_of_ringEquiv e, ← h5.spanFinrank_maximalIdeal,
    ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := T)] at h6
  have h7 : (maximalIdeal T).spanFinrank + 1 = (maximalIdeal S).spanFinrank := by exact_mod_cast h6
  have h8 := spanFinrank_maximalIdeal_le_of_mem_sq h2 f hf hker
  lia

/-- A surjection `π` of `A` onto `B` whose kernel lies in the prime ideal `q` induces a surjection
of the localization at `q` onto the one at the image `P` of `q`, with kernel generated by the one of
`π`. -/
private theorem exists_surjective_localization_atPrime {A B : Type*} [CommRing A] [CommRing B]
    (π : A →+* B) (hπ : Function.Surjective π) (q : Ideal A) [q.IsPrime] (hkq : RingHom.ker π ≤ q)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.AtPrime S q] :
    ∃ (P : Ideal B) (_ : P.IsPrime), (∀ x ∈ q, π x ∈ P) ∧
      ∃ f : S →+* Localization.AtPrime P, Function.Surjective f ∧
        (∀ x, f (algebraMap A S x) = algebraMap B _ (π x)) ∧
        RingHom.ker f = (RingHom.ker π).map (algebraMap A S) := by
  let P := q.map π
  have hP : P.IsPrime := Ideal.map_isPrime_of_surjective hπ hkq
  have hPq : P.comap π = q := (Ideal.comap_map_of_surjective π hπ q).trans
    (sup_eq_left.2 (RingHom.ker_eq_comap_bot π ▸ hkq))
  have hM : q.primeCompl.map π = P.primeCompl := by
    ext z
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact fun h ↦ hx (hPq ▸ h)
    · obtain ⟨x, rfl⟩ := hπ z
      exact ⟨x, fun h ↦ hz (Ideal.mem_map_of_mem π h), rfl⟩
  have : IsLocalization (q.primeCompl.map π) (Localization.AtPrime P) := by
    rw [hM]
    infer_instance
  exact ⟨P, hP, fun x hx ↦ Ideal.mem_map_of_mem π hx,
    IsLocalization.map (Localization.AtPrime P) π q.primeCompl.le_comap_map,
    IsLocalization.map_surjective_of_surjective _ _ _ hπ, fun x ↦ IsLocalization.map_eq _ x,
    IsLocalization.ker_map (Localization.AtPrime P) π hM⟩

/-- Let `A` be a Noetherian ring, `a` a nonzerodivisor of `A` and `π` a surjection of `A` onto a
polynomial ring over a regular ring with kernel $aA$. Let $t_1, \dots, t_n$ be elements which `π`
sends to distinct variables, and `S` the localization of `A` at a prime ideal which contains `a` and
the $t_i$. Then `S` is a regular local ring, and $a, t_1, \dots, t_n$ are a part of a regular system
of parameters. -/
theorem isRegularLocalRing_and_isPartOfRegularSystemOfParameters_cons {A κ : Type*} [CommRing A]
    [IsNoetherianRing A] [CommRing κ] [IsRegularRing κ]
    {ι : Type*} [Finite ι] {a : A} (ha : a ∈ nonZeroDivisors A) (π : A →+* MvPolynomial ι κ)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {a}) {n : ℕ} {σ : Fin n → ι}
    (hσ : Function.Injective σ) {t : Fin n → A} (ht : ∀ i, π (t i) = MvPolynomial.X (σ i))
    (q : Ideal A) [q.IsPrime] (haq : a ∈ q) (htq : ∀ i, t i ∈ q) (S : Type*)
    [CommRing S] [IsLocalRing S] [Algebra A S] [IsLocalization.AtPrime S q]
    (y : Fin (n + 1) → maximalIdeal S) (hy₀ : (y 0 : S) = algebraMap A S a)
    (hy : ∀ i : Fin n, (y i.succ : S) = algebraMap A S (t i)) :
    IsRegularLocalRing S ∧ IsPartOfRegularSystemOfParameters y := by
  have hkq : RingHom.ker π ≤ q := hker ▸ (Ideal.span_singleton_le_iff_mem q).2 haq
  obtain ⟨P, hP, hqP, f, hf, hfa, hfk⟩ :=
    exists_surjective_localization_atPrime π hπ q hkq S
  rw [hker, Ideal.map_span, Set.image_singleton] at hfk
  have hreg : IsRegularLocalRing (Localization.AtPrime P) := inferInstance
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing q.primeCompl S inferInstance
  have hfl : IsLocalHom f := .of_surjective f hf
  obtain ⟨h1, h2⟩ := isRegularLocalRing_and_notMem_maximalIdeal_sq_of_surjective
    (hy₀ ▸ (y 0).2) (IsLocalization.map_nonZeroDivisors_le q.primeCompl S ⟨a, ha, rfl⟩) f hf hfk
  refine ⟨h1, (isPartOfRegularSystemOfParameters_iff y).2 fun b hb ↦ ?_⟩
  rw [Fin.sum_univ_succ, hy₀] at hb
  have h3 : ∀ i : Fin n, b i.succ ∈ maximalIdeal S := fun i ↦ by
    refine (mem_maximalIdeal _).2 fun hu ↦ ?_
    refine (mem_maximalIdeal_of_sum_mul_X_mem_sq hσ P
      (fun i ↦ ht i ▸ hqP _ (htq i)) (fun i ↦ f (b i.succ)) ?_ i) (hu.map f)
    have h4 := Ideal.mem_map_of_mem f hb
    rw [Ideal.map_pow, map_maximalIdeal_of_surjective f hf, map_add, map_mul, hfa,
      show π a = 0 from (RingHom.mem_ker).1 (hker ▸ Ideal.mem_span_singleton_self a), map_zero,
      mul_zero, zero_add, map_sum] at h4
    simpa only [map_mul, hy, hfa, ht] using h4
  refine Fin.cases ?_ h3
  by_contra h0
  refine h2 (((maximalIdeal S ^ 2).unit_mul_mem_iff_mem (notMem_maximalIdeal.1 h0)).1
    ((Ideal.add_mem_iff_left _ (Ideal.sum_mem _ fun i _ ↦ ?_)).1 hb))
  rw [pow_two]
  exact Ideal.mul_mem_mul (h3 i) (y i.succ).2
