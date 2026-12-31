/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.Invariant.Galois

/-!
# Prime ideals of the integral closure in a normal extension

Let `A` be an integrally closed domain with fraction field `K` and `L` a finite normal extension of
`K`.  The automorphisms of `L` over `K` act transitively on the prime ideals of the integral closure
of `A` in `L` that lie over a given prime ideal of `A`.  The extension need not be separable.

## Main results

* `exists_galRestrict_comap_eq`: the action is transitive.

## References

* [Stacks Project, Tag 0BRI](https://stacks.math.columbia.edu/tag/0BRI)

## Tags

normal extension, integral closure, prime ideal
-/

@[expose] public section

variable {A K L : Type*} [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L]

/-- An element of a normal extension of `K` that is fixed by all automorphisms has a power in `K`,
up to the sign. -/
private theorem exists_neg_pow_eq_algebraMap [Normal K L] {x : L} (hx : ∀ σ : L ≃ₐ[K] L, σ x = x) :
    ∃ n ≠ 0, ∃ c : K, algebraMap K L c = (-x) ^ n := by
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hs : ((minpoly K x).map (algebraMap K L)).Splits := Normal.splits inferInstance x
  have hroots : ((minpoly K x).map (algebraMap K L)).roots =
      Multiset.replicate (minpoly K x).natDegree x := by
    refine Multiset.eq_replicate.2 ⟨?_, fun y hy ↦ ?_⟩
    · rw [← hs.natDegree_eq_card_roots, Polynomial.natDegree_map]
    · have h1 : Polynomial.aeval y (minpoly K x) = 0 := by
        have := Polynomial.isRoot_of_mem_roots hy
        rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at this
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := K) (L := L)
        (Algebra.IsAlgebraic.isAlgebraic x) h1
      rw [← hσ, hx]
  refine ⟨_, (minpoly.natDegree_pos hint).ne', (minpoly K x).coeff 0, ?_⟩
  rw [← Polynomial.coeff_map, hs.eq_prod_roots, hroots, Polynomial.leadingCoeff_map,
    minpoly.monic hint]
  simp [Polynomial.coeff_zero_eq_eval_zero]

variable (A K L) in
/-- The automorphisms of a normal extension `L` of `K` act transitively on the prime ideals of the
integral closure of `A` in `L` that lie over the same prime ideal of `A`. -/
theorem exists_galRestrict_comap_eq [IsIntegrallyClosed A] [IsFractionRing A K]
    [Normal K L] [FiniteDimensional K L] (B : Type*) [CommRing B] [Algebra A B] [Algebra B L]
    [IsScalarTower A B L] [IsIntegralClosure B A L] (P Q : Ideal B) [P.IsPrime] [Q.IsPrime]
    (h : P.under A = Q.under A) :
    ∃ σ : L ≃ₐ[K] L, Q.comap (galRestrict A K L B σ) = P := by
  let := IsIntegralClosure.MulSemiringAction A K L B
  have hsmul (σ : L ≃ₐ[K] L) (b : B) : σ • b = galRestrict A K L B σ b := rfl
  let B₀ := FixedPoints.subring B (L ≃ₐ[K] L)
  have : Algebra.IsInvariant B₀ B (L ≃ₐ[K] L) := ⟨fun b hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩
  have : SMulCommClass (L ≃ₐ[K] L) B₀ B := ⟨fun σ b c ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congrArg (· * _) (b.2 σ)⟩
  have hinj : Function.Injective (algebraMap B L) := IsIntegralClosure.algebraMap_injective B A L
  have h1 : P.under B₀ = Q.under B₀ := by
    ext ⟨b, hb⟩
    obtain ⟨n, hn, c, hc⟩ := exists_neg_pow_eq_algebraMap (K := K) (x := algebraMap B L b)
      fun σ ↦ (algebraMap_galRestrict_apply A σ b).symm.trans (congrArg _ (hb σ))
    have hcA : IsIntegral A c := by
      refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K L) (algebraMap K L).injective).1 ?_
      rw [IsScalarTower.coe_toAlgHom']
      rw [hc]
      exact ((IsIntegralClosure.isIntegral A L b).algebraMap.neg).pow n
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hcA
    have ha : algebraMap A B a = (-b) ^ n := hinj (by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A K L, hc]
      simp)
    have key (I : Ideal B) [I.IsPrime] : b ∈ I ↔ a ∈ I.under A := by
      rw [Ideal.mem_comap, ha, Ideal.IsPrime.pow_mem_iff_mem ‹_› n (Nat.pos_of_ne_zero hn),
        neg_mem_iff]
    exact (key P).trans ((SetLike.ext_iff.1 h a).trans (key Q).symm)
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq B₀ B (L ≃ₐ[K] L) P Q h1
  refine ⟨σ, ?_⟩
  ext b
  rw [hσ, Ideal.mem_comap, ← hsmul]
  exact Ideal.smul_mem_pointwise_smul_iff
