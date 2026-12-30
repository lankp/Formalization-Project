/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.CommutativeAlgebra.KrullDimension.SystemOfParameters.Regular
public import Preliminaries.CommutativeAlgebra.KummerAlgebra.Defs
import Preliminaries.CommutativeAlgebra.RegularLocalRing.ParameterTransfer

/-!
# Local equations in a regular local ring

## Main results

* `UniqueFactorizationMonoid.exists_eq_unit_mul_prod_pow`: an element each of whose prime factors
  divides one of the prime elements $f_i$ is a unit times a monomial in them.
* `isPartOfRegularParametersAt_of_embedding`: elements which generate the same ideals as distinct
  members of a regular system of parameters form part of one.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.37.
-/

public section

open IsLocalRing

/-- A nonzero element of a factorial domain each of whose prime factors divides a member of a finite
family of prime elements is a unit times a monomial in the family. -/
theorem UniqueFactorizationMonoid.exists_eq_unit_mul_prod_pow {A ι : Type*} [CommRing A]
    [IsDomain A] [UniqueFactorizationMonoid A] [Fintype ι] {f : ι → A} (hf : ∀ i, Prime (f i))
    {z : A} (hz : z ≠ 0) (h : ∀ q, Prime q → q ∣ z → ∃ i, q ∣ f i) :
    ∃ (u : Aˣ) (m : ι → ℕ), z = u * ∏ i, f i ^ m i := by
  classical
  induction z using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hz
  | h₂ x hx => exact ⟨hx.unit, 0, by simp⟩
  | h₃ x q hx hq ih =>
    obtain ⟨u, m, hm⟩ := ih hx fun q' hq' hd ↦ h q' hq' (hd.mul_left q)
    obtain ⟨i, hi⟩ := h q hq (dvd_mul_right q x)
    obtain ⟨v, hv⟩ := (hq.associated_of_dvd (hf i) hi).symm
    refine ⟨u * v, m + Pi.single i 1, ?_⟩
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, Pi.single_apply, pow_ite, pow_one,
      pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [← hv, hm, Units.val_mul]
    ring

/-- Elements of a Noetherian local ring which generate the same ideals as distinct members of a
regular system of parameters are linearly independent in the cotangent space. -/
theorem IsLocalRing.linearIndependent_toCotangent_of_embedding {A κ : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {n : ℕ} {r : Fin n → A}
    (hr : Ideal.span (Set.range r) = maximalIdeal A) (hdim : ringKrullDim A = n)
    (g : κ → maximalIdeal A) (e : κ ↪ Fin n)
    (he : ∀ i, Ideal.span {r (e i)} = Ideal.span {(g i : A)}) :
    LinearIndependent (ResidueField A) fun i ↦ (maximalIdeal A).toCotangent (g i) := by
  classical
  let t : Fin n → maximalIdeal A := Function.extend e g fun k ↦
    ⟨r k, hr ▸ Ideal.subset_span ⟨k, rfl⟩⟩
  have ht (j) : t (e j) = g j := e.injective.extend_apply _ _ _
  have h1 (k) : Ideal.span {(t k : A)} = Ideal.span {r k} := by
    by_cases hk : ∃ j, e j = k
    · obtain ⟨j, rfl⟩ := hk
      rw [ht, he]
    · exact congrArg (fun x : maximalIdeal A ↦ Ideal.span {(x : A)})
        (Function.extend_apply' _ _ _ hk)
  have h2 : Ideal.span (Set.range fun k ↦ (t k : A)) = maximalIdeal A := by
    rw [Ideal.span_range_eq_iSup, iSup_congr h1, ← Ideal.span_range_eq_iSup, hr]
  have h3 := (IsRegularLocalRing.of_card_le_ringKrullDim h2 (by rw [Fintype.card_fin, hdim])).2
  simpa only [Function.comp_def, ht] using! h3.comp e e.injective

/-- Let `C` be a localization of `B` at the prime ideal `p`.  If the members of a family which
vanish at `p` generate in `C` the same ideals as distinct members of a regular system of parameters,
then they form part of a regular system of parameters at `p`. -/
theorem isPartOfRegularParametersAt_of_embedding {B C ι : Type*} [CommRing B] [CommRing C]
    [IsLocalRing C] [IsNoetherianRing C] [Algebra B C] (a : ι → B) (p : Ideal B) [p.IsPrime]
    [IsLocalization.AtPrime C p] {rs : List C} (hrs : IsRegularSystemOfParametersList rs)
    (e : {i // a i ∈ p} ↪ Fin rs.length)
    (he : ∀ i, Ideal.span {rs.get (e i)} = Ideal.span {algebraMap B C (a i)}) :
    IsPartOfRegularParametersAt a p := by
  let φ : C ≃ₐ[B] Localization.AtPrime p := IsLocalization.algEquiv p.primeCompl _ _
  have : IsNoetherianRing (Localization.AtPrime p) :=
    isNoetherianRing_of_ringEquiv C φ.toRingEquiv
  refine linearIndependent_toCotangent_of_embedding (r := fun k ↦ φ (rs.get k)) ?_ ?_ _ e
    fun i ↦ ?_
  · rw [← IsLocalRing.map_ringEquiv_maximalIdeal φ.toRingEquiv, ← hrs.1, Ideal.ofList,
      Ideal.map_span]
    congr 1
    ext x
    simp [List.mem_iff_get]
  · rw [← hrs.2, ringKrullDim_eq_of_ringEquiv φ.toRingEquiv]
  · have := congrArg (Ideal.map φ) (he i)
    rwa [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      φ.commutes] at this
