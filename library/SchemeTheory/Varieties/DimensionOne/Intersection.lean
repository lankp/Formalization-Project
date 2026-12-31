/-
Added to AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316, by Pat Lank:
StacksFrontier/AlgebraicGeometry/Variety/DimensionOne/Intersection.lean
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import SchemeTheory.Varieties.DimensionOne.JacobsonInverse

/-!
# Intersections of one-dimensional semilocal domains

Let `B i` be finitely many Noetherian one-dimensional semilocal subrings of a common fraction field
`K` such that the multiplication maps `B i ⊗[ℤ] B j → K` are surjective for `i ≠ j`. Each `B i` is
the localization of the intersection `R` away from an element, and these elements generate the unit
ideal of `R`.

## Main results

* `Subring.exists_isLocalizationAway_of_forall_mem_iff`: the elements of `R`.
* `Subring.isOpenImmersion_specMap_of_forall_mem_iff`: the morphisms `Spec (B i) ⟶ Spec R` are open
  immersions.
* `Subring.iUnion_range_comap_of_forall_mem_iff`: their images cover `Spec R`.

## References

* [Stacks Project, Tag 09N3](https://stacks.math.columbia.edu/tag/09N3)
* [Stacks Project, Tag 09N4](https://stacks.math.columbia.edu/tag/09N4)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace Subring

universe u v

variable {K : Type u} [Field K]

/-- The elements of `K` that lie in the Jacobson radical of the subring `B`. -/
private def jacobsonAddSubgroup (B : Subring K) : AddSubgroup K :=
  (Ring.jacobson B).toAddSubgroup.map B.subtype.toAddMonoidHom

/-- An element of `B` lies in the subgroup if and only if it lies in the Jacobson radical. -/
private lemma coe_mem_jacobsonAddSubgroup {B : Subring K} {y : B} :
    (y : K) ∈ jacobsonAddSubgroup B ↔ y ∈ Ring.jacobson B := by
  refine ⟨fun ⟨z, hz, hzy⟩ ↦ ?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
  obtain rfl : z = y := Subtype.ext hzy
  exact hz

/-- The Jacobson radical of `B` is contained in `B`. -/
private lemma mem_of_mem_jacobsonAddSubgroup {B : Subring K} {x : K}
    (hx : x ∈ jacobsonAddSubgroup B) : x ∈ B := by
  obtain ⟨y, -, rfl⟩ := hx
  exact y.2

/-- The Jacobson radical of `B` is stable under multiplication by elements of `B`. -/
private lemma mul_mem_jacobsonAddSubgroup {B : Subring K} {b x : K} (hb : b ∈ B)
    (hx : x ∈ jacobsonAddSubgroup B) : b * x ∈ jacobsonAddSubgroup B := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨⟨b, hb⟩ * y, (Ring.jacobson B).mul_mem_left _ hy, rfl⟩

/-- If `u` is a unit of `B` and `x` lies in the Jacobson radical of `B`, then `u + x` is a unit of
`B`. -/
private lemma add_ne_zero_and_inv_mem {B : Subring K} {u x : K} (hu : u ∈ B) (hu' : u⁻¹ ∈ B)
    (hu0 : u ≠ 0) (hx : x ∈ jacobsonAddSubgroup B) : u + x ≠ 0 ∧ (u + x)⁻¹ ∈ B := by
  obtain ⟨y, hy, rfl⟩ := hx
  have h : IsUnit (⟨u, hu⟩ + y : B) := Ring.isUnit_add_of_isUnit_of_mem_jacobson
    (IsUnit.of_mul_eq_one ⟨u⁻¹, hu'⟩ (Subtype.ext (mul_inv_cancel₀ hu0))) hy
  exact ⟨fun h0 ↦ h.ne_zero (Subtype.ext h0), Submonoid.inv_mem_of_isUnit h⟩

/-- Let `x` lie in the Jacobson radical of a one-dimensional domain `B` with fraction field `K`. For
each `z` in `K`, the element `x ^ n * z` lies in the Jacobson radical of `B` for large `n`. -/
private lemma exists_forall_pow_mul_mem_jacobsonAddSubgroup {B : Subring K} [IsFractionRing B K]
    (h_dim : ringKrullDim B = 1) {x : K} (hx : x ∈ jacobsonAddSubgroup B) (z : K) :
    ∃ N : ℕ, ∀ n ≥ N, x ^ n * z ∈ jacobsonAddSubgroup B := by
  have := Ring.dimensionLEOne_of_ringKrullDim_eq_one h_dim
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨m, b, hb⟩ := Ring.exists_algebraMap_eq_pow_mul y hy z
  refine ⟨m + 1, fun n hn ↦ ?_⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨y ^ l * b * y, (Ring.jacobson B).mul_mem_left _ hy, ?_⟩
  have hb' : (b : K) = (y : K) ^ m * z := hb
  change (y : K) ^ l * b * y = (y : K) ^ (m + 1 + l) * z
  rw [hb']
  ring

section Family

variable {ι : Type v} [Finite ι] (B : ι → Subring K) [∀ i, IsFractionRing (B i) K]
  (h_dim : ∀ i, ringKrullDim (B i) = 1)

include h_dim

/-- Suppose that `a i` lies in `B i` and that its inverse lies in the Jacobson radical of `B j` for
all `j ≠ i`. If there is an index other than `i`, then some `t ≠ 0` lies in the Jacobson radical of
`B i` and its inverse lies in the Jacobson radical of `B j` for all `j ≠ i`. -/
private lemma exists_mem_jacobson_inv_mem_jacobson (a : ι → K) (ha0 : ∀ i, a i ≠ 0)
    (ha : ∀ i, a i ∈ B i) (hinv : ∀ i j, j ≠ i → (a i)⁻¹ ∈ jacobsonAddSubgroup (B j)) {i k : ι}
    (hk : k ≠ i) :
    ∃ t ≠ 0, t ∈ jacobsonAddSubgroup (B i) ∧ ∀ j ≠ i, t⁻¹ ∈ jacobsonAddSubgroup (B j) := by
  classical
  let _ := Fintype.ofFinite ι
  let c : K := ∏ j ∈ Finset.univ.erase i, (a j)⁻¹
  have hc : c ∈ jacobsonAddSubgroup (B i) := by
    have hki : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
    rw [show c = _ from (Finset.prod_erase_mul _ _ hki).symm]
    exact mul_mem_jacobsonAddSubgroup (prod_mem fun j hj ↦ mem_of_mem_jacobsonAddSubgroup
      (hinv j i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm)) (hinv k i hk.symm)
  have hN (j : ι) : ∃ N : ℕ, j ≠ i → ∀ n ≥ N, (a i)⁻¹ ^ n * c⁻¹ ∈ jacobsonAddSubgroup (B j) := by
    by_cases hj : j = i
    · exact ⟨0, fun h ↦ (h hj).elim⟩
    · obtain ⟨N, hN⟩ :=
        exists_forall_pow_mul_mem_jacobsonAddSubgroup (h_dim j) (hinv i j hj) c⁻¹
      exact ⟨N, fun _ ↦ hN⟩
  choose N hN using hN
  refine ⟨a i ^ Finset.univ.sup N * c, mul_ne_zero (pow_ne_zero _ (ha0 i))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero (ha0 j)),
    mul_mem_jacobsonAddSubgroup (pow_mem (ha i) _) hc, fun j hj ↦ ?_⟩
  rw [mul_inv, ← inv_pow]
  exact hN j hj _ (Finset.le_sup (Finset.mem_univ j))

variable [∀ i, IsNoetherianRing (B i)] [∀ i, Finite (MaximalSpectrum (B i))]
  (h_surj : ∀ i j, i ≠ j → Function.Surjective
    (Algebra.TensorProduct.lift (B := B j) (B i).subtype.toIntAlgHom
      (B j).subtype.toIntAlgHom (fun _ _ ↦ Commute.all _ _)))

include h_surj

/-- For each `i` there is a unit `r` of `B i` that lies in the Jacobson radical of `B j` for all
`j ≠ i`. -/
private lemma exists_unit_mem_jacobson (i : ι) :
    ∃ r ≠ 0, r ∈ B i ∧ r⁻¹ ∈ B i ∧ ∀ j ≠ i, r ∈ jacobsonAddSubgroup (B j) := by
  have h (i : ι) := Ring.exists_ne_zero_inverse_mem_jacobson_of_tensorProduct_surjective (B i)
    (fun j : {j // j ≠ i} ↦ B j) (fun j ↦ h_dim j) fun j ↦ h_surj i j j.2.symm
  choose a ha0 hainv using h
  have hinv (i j : ι) (hj : j ≠ i) : ((a i : K))⁻¹ ∈ jacobsonAddSubgroup (B j) := by
    obtain ⟨y, hy, hyj⟩ := hainv i ⟨j, hj⟩
    rw [Ideal.jacobson_bot] at hyj
    exact hy ▸ coe_mem_jacobsonAddSubgroup.mpr hyj
  by_cases hk : ∃ k, k ≠ i
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨t, ht0, ht, htinv⟩ := exists_mem_jacobson_inv_mem_jacobson B h_dim (fun i ↦ (a i : K))
      (fun i h ↦ ha0 i (Subtype.ext h)) (fun i ↦ (a i).2) hinv hk
    have hone := add_ne_zero_and_inv_mem (one_mem (B i)) (by simp) one_ne_zero ht
    refine ⟨(1 + t)⁻¹, inv_ne_zero hone.1, hone.2, ?_, fun j hj ↦ ?_⟩
    · rw [inv_inv]
      exact add_mem (one_mem _) (mem_of_mem_jacobsonAddSubgroup ht)
    · have h := add_ne_zero_and_inv_mem (one_mem (B j)) (by simp) one_ne_zero (htinv j hj)
      have heq : (1 + t)⁻¹ = (1 + t⁻¹)⁻¹ * t⁻¹ := by
        rw [← mul_inv, add_mul, one_mul, inv_mul_cancel₀ ht0, add_comm]
      rw [heq]
      exact mul_mem_jacobsonAddSubgroup h.2 (htinv j hj)
  · exact ⟨1, one_ne_zero, one_mem _, by simp, fun j hj ↦ (hk ⟨j, hj⟩).elim⟩

/-- Let `R` be the intersection of the subrings `B i`. There are elements `r i` of `R` generating
the unit ideal such that each `B i` is the localization of `R` away from `r i`. -/
theorem exists_isLocalizationAway_of_forall_mem_iff [Nonempty ι] {R : Subring K}
    (hR : ∀ x, x ∈ R ↔ ∀ i, x ∈ B i) :
    ∃ r : ι → R, Ideal.span (Set.range r) = ⊤ ∧ ∀ i,
      letI := (Subring.inclusion fun x hx ↦ (hR x).mp hx i : R →+* B i).toAlgebra
      IsLocalization.Away (r i) (B i) := by
  classical
  let _ := Fintype.ofFinite ι
  choose r hr0 hr hrinv hrj using exists_unit_mem_jacobson B h_dim h_surj
  have hrR (i : ι) : r i ∈ R := (hR _).mpr fun j ↦ (eq_or_ne j i).elim (fun h ↦ h ▸ hr i)
    fun h ↦ mem_of_mem_jacobsonAddSubgroup (hrj i j h)
  refine ⟨fun i ↦ ⟨r i, hrR i⟩, ?_, fun i ↦ ?_⟩
  · have hsum (j : ι) := add_ne_zero_and_inv_mem (hr j) (hrinv j) (hr0 j)
      (sum_mem (t := Finset.univ.erase j) fun i hi ↦ hrj i j (Finset.ne_of_mem_erase hi).symm)
    simp only [Finset.add_sum_erase _ _ (Finset.mem_univ _)] at hsum
    have hinv : (∑ i, r i)⁻¹ ∈ R := (hR _).mpr fun j ↦ (hsum j).2
    refine Ideal.eq_top_of_isUnit_mem _
      (sum_mem fun i _ ↦ Ideal.subset_span (Set.mem_range_self i))
      (IsUnit.of_mul_eq_one (⟨_, hinv⟩ : R) (Subtype.ext ?_)) (x := ∑ i, ⟨r i, hrR i⟩)
    simpa using mul_inv_cancel₀ (hsum (Classical.arbitrary ι)).1
  · let _ := (Subring.inclusion fun x hx ↦ (hR x).mp hx i : R →+* B i).toAlgebra
    refine IsLocalization.Away.mk _ (IsUnit.of_mul_eq_one (⟨_, hrinv i⟩ : B i)
      (Subtype.ext (mul_inv_cancel₀ (hr0 i)))) (fun z ↦ ?_) fun a b hab ↦ ⟨0, ?_⟩
    · have hN (j : ι) : ∃ N : ℕ, ∀ n ≥ N, r i ^ n * z ∈ B j := (eq_or_ne j i).elim
        (fun h ↦ ⟨0, fun n _ ↦ (congrArg (_ ∈ B ·) h).mpr (mul_mem (pow_mem (hr i) n) z.2)⟩) fun h ↦
          (exists_forall_pow_mul_mem_jacobsonAddSubgroup (h_dim j) (hrj i j h) z).imp
            fun _ hN n hn ↦ mem_of_mem_jacobsonAddSubgroup (hN n hn)
      choose N hN using hN
      exact ⟨Finset.univ.sup N, ⟨r i ^ Finset.univ.sup N * z,
        (hR _).mpr fun j ↦ hN j _ (Finset.le_sup (Finset.mem_univ j))⟩,
        Subtype.ext (mul_comm _ _)⟩
    · rw [Subring.inclusion_injective _ hab]

/-- Let `R` be the intersection of the subrings `B i`. The morphisms `Spec (B i) ⟶ Spec R` are open
immersions. -/
theorem isOpenImmersion_specMap_of_forall_mem_iff {R : Subring K}
    (hR : ∀ x, x ∈ R ↔ ∀ i, x ∈ B i) (i : ι) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Subring.inclusion fun x hx ↦ (hR x).mp hx i : R →+* B i))) := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨r, -, hr⟩ := exists_isLocalizationAway_of_forall_mem_iff B h_dim h_surj hR
  let _ := (Subring.inclusion fun x hx ↦ (hR x).mp hx i : R →+* B i).toAlgebra
  have := hr i
  exact IsOpenImmersion.of_isLocalization (R := R) (S := B i) (r i)

/-- Let `R` be the intersection of the subrings `B i`. The images of the morphisms
`Spec (B i) ⟶ Spec R` cover `Spec R`. -/
theorem iUnion_range_comap_of_forall_mem_iff [Nonempty ι] {R : Subring K}
    (hR : ∀ x, x ∈ R ↔ ∀ i, x ∈ B i) :
    ⋃ i, Set.range (PrimeSpectrum.comap
      (Subring.inclusion fun x hx ↦ (hR x).mp hx i : R →+* B i)) = Set.univ := by
  obtain ⟨r, hspan, hr⟩ := exists_isLocalizationAway_of_forall_mem_iff B h_dim h_surj hR
  refine Set.eq_univ_iff_forall.mpr fun p ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i, r i ∉ p.asIdeal := by
    by_contra h
    push Not at h
    exact p.isPrime.ne_top (top_le_iff.mp (hspan ▸ Ideal.span_le.mpr (Set.range_subset_iff.mpr h)))
  let _ := (Subring.inclusion fun x hx ↦ (hR x).mp hx i : R →+* B i).toAlgebra
  have := hr i
  exact Set.mem_iUnion.mpr ⟨i, (PrimeSpectrum.localization_away_comap_range (B i) (r i)).ge hi⟩

end Family

end Subring
