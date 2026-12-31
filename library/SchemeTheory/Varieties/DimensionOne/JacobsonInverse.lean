/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/DimensionOne/JacobsonInverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.DimensionOne.Valuation

/-!
# An element whose inverse lies in several Jacobson radicals

Let `A` and finitely many rings `B i` be subrings of a common fraction field `K`. Each `B i` is a
Noetherian one-dimensional semilocal domain, and each multiplication map `A ⊗[ℤ] B i → K` is
surjective. Then some nonzero element of `A` has its inverse in the Jacobson radical of every `B i`.

## Main results

* `Ring.exists_ne_zero_inverse_mem_jacobson_of_tensorProduct_surjective`: the element of `A`.

## References

* [Stacks Project, Tag 09N5](https://stacks.math.columbia.edu/tag/09N5)
-/

@[expose] public section

namespace Ring

universe u v

/-- The integral closure of a one-dimensional domain is not a field. -/
private lemma not_isField_integralClosure {K : Type u} [Field K] (B : Subring K)
    (h_dim : ringKrullDim B = 1) :
    ¬ IsField (integralClosure B K) := fun h ↦
  have hB : IsField B := isField_of_isIntegral_of_isField (S := integralClosure B K)
    (fun _ _ hab ↦ Subtype.ext (congrArg (fun z : integralClosure B K ↦ (z : K)) hab)) h
  one_ne_zero (h_dim.symm.trans (ringKrullDim_eq_zero_of_isField hB))

section

variable {K : Type u} [Field K] (B : Subring K) [IsFractionRing B K]

/-- The integral closure of a Noetherian one-dimensional domain is a Dedekind domain. -/
private lemma isDedekindDomain_integralClosure [IsNoetherianRing B] (h_dim : ringKrullDim B = 1) :
    IsDedekindDomain (integralClosure B K) :=
  have := dimensionLEOne_of_ringKrullDim_eq_one h_dim
  (IsIntegralClosure.isDedekindDomain_and_comap_surjective_and_quasiFinite B K K _).1

/-- The integral closure of a Noetherian one-dimensional semilocal domain has finitely many height
one primes. -/
private lemma finite_heightOneSpectrum_integralClosure [IsNoetherianRing B]
    [Finite (MaximalSpectrum B)] (h_dim : ringKrullDim B = 1) :
    Finite (IsDedekindDomain.HeightOneSpectrum (integralClosure B K)) :=
  have := dimensionLEOne_of_ringKrullDim_eq_one h_dim
  have := isDedekindDomain_integralClosure B h_dim
  have := IsIntegralClosure.finite_maximalSpectrum B K (integralClosure B K)
  .of_equiv _ (IsDedekindDomain.HeightOneSpectrum.equivMaximalSpectrum
    (not_isField_integralClosure B h_dim)).symm

/-- Let `x` have valuation greater than one at each height one prime of the integral closure of `B`.
A positive power of `x⁻¹` lies in the Jacobson radical of `B`. -/
private lemma exists_pow_inv_mem_jacobson (h_dim : ringKrullDim B = 1)
    [IsDedekindDomain (integralClosure B K)] [IsFractionRing (integralClosure B K) K] {x : K}
    (hx : ∀ p : IsDedekindDomain.HeightOneSpectrum (integralClosure B K), 1 < p.valuation K x) :
    ∃ n ≠ 0, ∃ y : B, (y : K) = x⁻¹ ^ n ∧ y ∈ Ideal.jacobson (⊥ : Ideal B) := by
  have := dimensionLEOne_of_ringKrullDim_eq_one h_dim
  obtain ⟨z, hz, hzj⟩ := exists_mem_jacobson_of_valuation_lt_one (x := x⁻¹)
    (not_isField_integralClosure B h_dim) fun p ↦ by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (hx p)
  obtain ⟨n, hn, y, hy, hyj⟩ := exists_pos_pow_mem_jacobson (R := B) (K := K) z hzj
  refine ⟨n, hn, y, ?_, hyj⟩
  rw [← hz, ← map_pow, ← hy]
  exact IsScalarTower.algebraMap_apply B (integralClosure B K) K y

end

/-- Let `A` and finitely many Noetherian one-dimensional semilocal domains `B i` be subrings of a
common fraction field `K`. If the multiplication maps `A ⊗[ℤ] B i → K` are surjective, then some
nonzero element of `A` has its inverse in the Jacobson radical of every `B i`. -/
@[stacks 09N5]
theorem exists_ne_zero_inverse_mem_jacobson_of_tensorProduct_surjective
    {K : Type u} [Field K] {ι : Type v} [Finite ι]
    (A : Subring K) (B : ι → Subring K)
    [IsFractionRing A K] [∀ i, IsFractionRing (B i) K]
    [∀ i, IsNoetherianRing (B i)] [∀ i, Finite (MaximalSpectrum (B i))]
    (h_dim : ∀ i, ringKrullDim (B i) = 1)
    (h_surj : ∀ i, Function.Surjective
      (Algebra.TensorProduct.lift (B := B i) A.subtype.toIntAlgHom
        (B i).subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _))) :
    ∃ x : A, x ≠ 0 ∧ ∀ i, ∃ y : B i,
      (y : K) = (x : K)⁻¹ ∧ y ∈ Ideal.jacobson (⊥ : Ideal (B i)) := by
  classical
  let C (i : ι) := integralClosure (B i) K
  have (i : ι) : IsDedekindDomain (C i) := isDedekindDomain_integralClosure (B i) (h_dim i)
  have (i : ι) : IsFractionRing (C i) K :=
    integralClosure.isFractionRing_of_finite_extension K K
  have (i : ι) : Finite (IsDedekindDomain.HeightOneSpectrum (C i)) :=
    finite_heightOneSpectrum_integralClosure (B i) (h_dim i)
  let J := (i : ι) × IsDedekindDomain.HeightOneSpectrum (C i)
  let v : J → Valuation K (WithZero (Multiplicative ℤ)) := fun j ↦ j.2.valuation K
  have hwitness (j : J) : ∃ x : A, 1 < v j x := by
    refine Valuation.exists_one_lt_of_tensorProduct_surjective A (B j.1) (v j) ?_
      (fun b ↦ j.2.valuation_le_one (algebraMap (B j.1) (C j.1) b)) (h_surj j.1)
    obtain ⟨z, hz⟩ := j.2.valuation_surjective K (WithZero.exp (1 : ℤ))
    refine ⟨z, ?_⟩
    change 1 < j.2.valuation K z
    rw [hz]
    exact WithZero.exp_lt_exp.mpr (by decide : (0 : ℤ) < 1)
  let _ := Fintype.ofFinite J
  obtain ⟨x, hx, hxv⟩ :=
    Valuation.exists_ne_zero_forall_one_lt A v Finset.univ (fun j _ ↦ hwitness j)
  choose n hn y hy hyj using fun i ↦
    exists_pow_inv_mem_jacobson (B i) (h_dim i) fun p ↦ hxv ⟨i, p⟩ (Finset.mem_univ _)
  let _ := Fintype.ofFinite ι
  refine ⟨x ^ ∏ i, n i, pow_ne_zero _ hx, fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  have hk0 : k ≠ 0 := fun h ↦
    Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hn i) (by simpa [h] using hk)
  refine ⟨y i ^ k, ?_, (Ideal.jacobson ⊥).pow_mem_of_mem (hyj i) k (Nat.pos_of_ne_zero hk0)⟩
  simp only [Subring.coe_pow, hy i, ← pow_mul, ← hk, inv_pow]

end Ring
