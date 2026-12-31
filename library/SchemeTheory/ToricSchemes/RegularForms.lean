/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import SchemeTheory.ToricSchemes.HalfSpaceForms
public import SchemeTheory.ToricSchemes.RayGenerator

import Preliminaries.CommutativeAlgebra.MonoidAlgebra.MapDomain
import Preliminaries.CommutativeAlgebra.MonoidAlgebra.UniqueFactorization

/-!
# Forms on an affine toric variety

Let `σ` be a strongly convex rational cone, `K` the fraction field of $k[M]$ and
$β = \operatorname{dlog} χ^{u_1} ∧ … ∧ \operatorname{dlog} χ^{u_d}$ for a basis of `M`.  The forms
of degree `d` that are regular in codimension one on the affine variety of $k[σ^∨ ∩ M]$ are the
linear combinations of the $χ^u β$ for the lattice points `u` in the interior of the dual cone.  The
torus and the half-spaces of the ray generators of `σ` cover this variety in codimension one, and
the forms are the intersection of those on the torus and on the half-spaces.

## Main results

* `DCAG.Toric.exists_single_notMem_or_exists_isRayGenerator`: the covering in codimension one.
* `DCAG.Toric.isRegularInHeightOne_dualMonoid_iff`,
  `DCAG.Toric.isRegularInHeightOne_iff_mem_span`: the forms that are regular in codimension one.
* `DCAG.Toric.linearIndependent_character_smul_torusForm`: the $χ^u β$ are linearly
  independent.
* `DCAG.Toric.IsRationalCone.character_smul_torusForm_mem_integralForms`: the $χ^u β$ are
  forms of every discrete valuation ring over $k[σ^∨ ∩ M]$.
* `DCAG.Toric.isLocalizationAway_of_mem_positiveCharacters`: the torus is the locus where
  $χ^u$ is invertible.
* `DCAG.Toric.isLocalizationAway_halfSpace`: the same for the half-space of a ray generator.

## References

* [Dan78] V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys 33 (1978), 97–154.

## Tags

toric variety, differential form, canonical module
-/

@[expose] public section

open Module AddMonoidAlgebra PointedCone KaehlerDifferential
open scoped TensorProduct

universe u

namespace DCAG.Toric

variable {k K : Type u} [Field k] [Field K] {M : Type u} [AddCommGroup M] [Algebra k[M] K]
  [Algebra k K] [IsScalarTower k k[M] K] [IsFractionRing k[M] K] {d : ℕ}
  [Module.Free ℤ M] [Module.Finite ℤ M] {F : Type*} [Field F] [LinearOrder F]
  [IsStrictOrderedRing F] {σ : PointedCone F (F ⊗[ℤ] Dual ℤ M)}

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- For `u` in the interior of the dual cone the ring $k[M]$ of the torus is the localization of
$k[σ^∨ ∩ M]$ at $χ^u$. -/
theorem isLocalizationAway_of_mem_positiveCharacters (hσ : IsRationalCone σ) {u : M}
    (hu : u ∈ positiveCharacters σ) :
    letI := (mapDomainRingHom k (dualMonoid σ).subtype).toAlgebra
    IsLocalization.Away
      (single ⟨u, positiveCharacters_subset_dualMonoid hσ hu⟩ 1 : k[dualMonoid σ]) k[M] :=
  isLocalizationAway_addMonoidAlgebra _ (hσ.exists_add_nsmul_mem_dualMonoid hu)

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- Let `u` be zero on the ray generator `j` of `σ` and positive on the others.  Then the ring of
the half-space of `j` is the localization of $k[σ^∨ ∩ M]$ at $χ^u$. -/
theorem isLocalizationAway_halfSpace (hσ : IsRationalCone σ) {j : Dual ℤ M}
    (hle : dualMonoid σ ≤ halfSpace j) {u : dualMonoid σ} (hu : j u = 0)
    (hpos : ∀ i, IsRayGenerator σ i → i ≠ j → 0 < i (u : M)) :
    letI := (mapDomainRingHom k (AddSubmonoid.inclusion hle)).toAlgebra
    IsLocalization.Away (single u 1 : k[dualMonoid σ]) k[halfSpace j] := by
  obtain ⟨t, ht, -⟩ := hσ.exists_finset_isRayGenerator
  have h := isLocalization_mapDomain (R := k) (AddSubmonoid.inclusion hle)
    (Set.inclusion_injective hle) (AddSubmonoid.multiples u) (by
      rintro _ ⟨n, rfl⟩
      refine IsAddUnit.of_add_eq_zero ⟨-(n • (u : M)), by simp [mem_halfSpace, hu]⟩ (Subtype.ext ?_)
      simp) fun x ↦ by
    let n := ∑ i ∈ t, (i (x : M)).natAbs
    have hmem : (x : M) + n • (u : M) ∈ dualMonoid σ := hσ.mem_dualMonoid_iff.2 fun i hi ↦ by
      rw [map_add, map_nsmul, nsmul_eq_mul]
      rcases eq_or_ne i j with rfl | h
      · rw [hu, mul_zero, add_zero]; exact x.2
      · have h1 : (i (x : M)).natAbs ≤ n := Finset.single_le_sum
          (f := fun i : Dual ℤ M ↦ (i (x : M)).natAbs) (fun _ _ ↦ Nat.zero_le _) ((ht i).2 hi)
        have h2 : (n : ℤ) ≤ n * i (u : M) := le_mul_of_one_le_right (by lia) (hpos i hi h)
        lia
    exact ⟨⟨_, hmem⟩, _, ⟨n, rfl⟩, Subtype.ext (by simp)⟩
  rwa [map_multiples_eq_powers] at h

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The exponents of an element of $k[σ^∨ ∩ M]$ in the kernel of the restriction to the divisor of
the ray generator `j` are positive on `j`. -/
private theorem pos_of_boundaryHom_eq_zero {j : Dual ℤ M} (hle : dualMonoid σ ≤ halfSpace j)
    {f : k[dualMonoid σ]}
    (hf : boundaryHom k j (mapDomainRingHom k (AddSubmonoid.inclusion hle) f) = 0)
    {v : dualMonoid σ} (hv : f.coeff v ≠ 0) : 0 < j v := by
  refine (boundaryHom_eq_zero_iff j).1 hf (AddSubmonoid.inclusion hle v)
    (Finsupp.mem_support_iff.2 ?_)
  have h := Finsupp.mapDomain_apply_of_injective (f := AddSubmonoid.inclusion hle)
    (Set.inclusion_injective hle) f.coeff v
  exact fun h0 ↦ hv (h.symm.trans h0)

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- If a prime ideal `q` of $k[σ^∨ ∩ M]$ contains the $χ^u$ for all `u` in the interior of the dual
cone, then it contains the ideal of the divisor of a ray generator. -/
private theorem exists_ker_boundaryHom_le (hσ : IsRationalCone σ) {q : Ideal k[dualMonoid σ]}
    (hq : q.IsPrime) (h : ∀ u : dualMonoid σ, (u : M) ∈ positiveCharacters σ → single u 1 ∈ q) :
    ∃ j, IsRayGenerator σ j ∧ ∃ hle : dualMonoid σ ≤ halfSpace j, RingHom.ker
      ((boundaryHom k j).toRingHom.comp (mapDomainRingHom k (AddSubmonoid.inclusion hle))) ≤ q := by
  by_contra hc
  push Not at hc
  obtain ⟨t, ht, -⟩ := hσ.exists_finset_isRayGenerator
  have key (j : t) : ∃ v : dualMonoid σ, 0 < j.1 v ∧ single v (1 : k) ∉ q := by
    have hle : dualMonoid σ ≤ halfSpace j.1 := fun v hv ↦
      hσ.mem_dualMonoid_iff.1 hv j ((ht j).1 j.2)
    obtain ⟨f, hf, hfq⟩ := IsConcreteLE.not_le_iff_exists.1 (hc j ((ht j).1 j.2) hle)
    obtain ⟨v, hv, hvq⟩ : ∃ v ∈ f.coeff.support, single v (f.coeff v) ∉ q := by
      by_contra hall
      push Not at hall
      exact hfq (by rw [← sum_coeff_single f]; exact sum_mem hall)
    refine ⟨v, pos_of_boundaryHom_eq_zero hle hf (Finsupp.mem_support_iff.1 hv), fun hmem ↦ hvq ?_⟩
    have : single v (f.coeff v) = single 0 (f.coeff v) * single v (1 : k) := by
      simp [single_mul_single]
    exact this ▸ q.mul_mem_left _ hmem
  choose v hv hvq using key
  have hprod : single (∑ i, v i) (1 : k) = ∏ i, single (v i) (1 : k) :=
    map_prod (of k (dualMonoid σ)) (fun i ↦ Multiplicative.ofAdd (v i)) Finset.univ
  have hmem := h (∑ i, v i) fun j hj ↦ by
    rw [AddSubmonoid.coe_finsetSum, map_sum]
    exact (hv ⟨j, (ht j).2 hj⟩).trans_le (Finset.single_le_sum
      (f := fun i ↦ j (v i : M)) (fun i _ ↦ hσ.mem_dualMonoid_iff.1 (v i).2 j hj)
        (Finset.mem_univ _))
  rw [hprod, hq.prod_mem_iff] at hmem
  obtain ⟨i, -, hi⟩ := hmem
  exact hvq i hi

/-- **The torus and the half-spaces cover the variety of `σ` in codimension one** [Dan78, 4.3]: a
prime ideal of height one of $k[σ^∨ ∩ M]$ does not contain $χ^u$ for some `u` in the interior of the
dual cone, or there is a ray generator `j` such that it does not contain $χ^u$ for any `u` with
$j(u) = 0$. -/
theorem exists_single_notMem_or_exists_isRayGenerator [Archimedean F] (hσ : IsRationalCone σ)
    {q : Ideal k[dualMonoid σ]} (hq : q.IsPrime) (hq1 : q.height = 1) :
    (∃ u : dualMonoid σ, (u : M) ∈ positiveCharacters σ ∧ single u 1 ∉ q) ∨
      ∃ j, IsRayGenerator σ j ∧ ∀ u : dualMonoid σ, j u = 0 → single u 1 ∉ q := by
  classical
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  push Not at h
  obtain ⟨j, hj, hle, hjq⟩ := exists_ker_boundaryHom_le hσ hq h
  refine ⟨j, hj, fun u hu huq ↦ ?_⟩
  have := isDomain_addMonoidAlgebra_addSubmonoid (k := k) (dualMonoid σ)
  have := AddMonoidAlgebra.isDomain k M
  let φ := (boundaryHom k j).toRingHom.comp (mapDomainRingHom k (AddSubmonoid.inclusion hle))
  have hφ (v : dualMonoid σ) : φ (single v 1) = if j v = 0 then single (v : M) 1 else 0 := by
    simp [φ, boundaryHom]
  have hker : RingHom.ker φ = q := by
    by_contra hne
    have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (hjq.lt_of_ne hne)
    have h1 : (RingHom.ker φ).height = 0 := by
      rw [hq1] at h1
      exact le_zero_iff.1 ((ENat.add_le_add_iff_right ENat.one_ne_top).1
        (h1.trans_eq (zero_add 1).symm))
    rw [Ideal.height_eq_zero_iff_eq_bot] at h1
    obtain ⟨v, hv⟩ := hσ.nonempty_positiveCharacters
    let v' : dualMonoid σ := ⟨v, positiveCharacters_subset_dualMonoid hσ hv⟩
    have h2 : single v' (1 : k) ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, hφ, ite_eq_right (zero_lt_one.trans_le (hv j hj)).ne']
    rw [h1, Ideal.mem_bot] at h2
    simp at h2
  rw [← hker, RingHom.mem_ker, hφ, ite_eq_left hu] at huq
  simp at huq

omit [IsScalarTower k k[M] K] [IsFractionRing k[M] K] in
/-- **Lemma 5.6** (`lem:toric-dvr`): the forms $χ^u β$ for the `u` in the interior of the dual
cone are forms of every discrete valuation ring of `K` which contains the ring of $σ^∨ ∩ M$.

Source statement: "Let $k$ be an algebraically closed field, $T$ a torus of Krull dimension $d$ over
$k$, $\sigma$ a cone, and $R$ the local ring at a point of a variety over $k$ with function field
$k(T)$. If $R$ is a discrete valuation ring and
$k[\sigma^\vee \cap \operatorname{X}^\ast(T)] \subseteq R$, then
$\chi^u \beta_T \in \Omega^d_{R/k}$ for every $u \in \operatorname{X}^\ast(T)^+_\sigma$."

Here `k` is an arbitrary field, and `R` is any discrete valuation ring over `k` with fraction field
`K`.  The module `integralForms k R K d` is the image of $\Omega^d_{R/k}$ in $\Omega^d_{K/k}$. -/
@[paper Lan26n "lem:toric-dvr"]
theorem IsRationalCone.character_smul_torusForm_mem_integralForms (hσ : IsRationalCone σ)
    (b : Basis (Fin d) ℤ M) (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra k R] [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K]
    (hR : ∀ v ∈ dualMonoid σ, (character k K v : K) ∈ Set.range (algebraMap R K)) {u : M}
    (hu : u ∈ positiveCharacters σ) :
    (character k K u : K) • torusForm k K b ∈ integralForms k R K d :=
  Toric.character_smul_torusForm_mem_integralForms k K b R hR
    (hσ.exists_add_nsmul_mem_dualMonoid hu)

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The forms with exponents in the interior of the dual cone are those with exponents in $j > 0$
for every ray generator `j`. -/
theorem mem_supportedForms_positiveCharacters_iff (b : Basis (Fin d) ℤ M) {ω : ⋀[K]^d Ω[K⁄k]} :
    ω ∈ supportedForms k K b (positiveCharacters σ) ↔ ω ∈ supportedForms k K b Set.univ ∧
      ∀ j, IsRayGenerator σ j → ω ∈ supportedForms k K b {u | 0 < j u} := by
  refine ⟨fun h ↦ ⟨supportedForms_mono b (Set.subset_univ _) h, fun j hj ↦
    supportedForms_mono b (fun u (hu : u ∈ positiveCharacters σ) ↦ hu j hj) h⟩, fun ⟨h, h'⟩ ↦ ?_⟩
  obtain ⟨f, -, rfl⟩ := (mem_supportedForms_iff k K).1 h
  refine (mem_supportedForms_iff k K).2 ⟨f, fun u hu j hj ↦ ?_, rfl⟩
  obtain ⟨g, hg, hgf⟩ := (mem_supportedForms_iff k K).1 (h' j hj)
  obtain rfl := IsFractionRing.injective k[M] K
    (smul_left_injective K (torusForm_ne_zero k K b) hgf)
  exact hg hu

section Cover

variable (hσ : IsRationalCone σ) [Algebra k[dualMonoid σ] K]
  [IsScalarTower k k[dualMonoid σ] K]
  (hi : ∀ u, algebraMap k[dualMonoid σ] K (single u 1) = character k K (u : M))
  (b : Basis (Fin d) ℤ M) {ω : ⋀[K]^d Ω[K⁄k]}

include hσ hi

/-- The forms that are regular in height one on $k[σ^∨ ∩ M]$ are so on the torus, and a form that is
regular in height one on the torus is so at the prime ideals of the torus. -/
private theorem supportedForms_univ_of_isRegularInHeightOne {u : dualMonoid σ}
    (hu : (u : M) ∈ positiveCharacters σ) :
    (IsRegularInHeightOne k k[dualMonoid σ] ω → ω ∈ supportedForms k K b Set.univ) ∧
      (ω ∈ supportedForms k K b Set.univ → ∀ q : Ideal k[dualMonoid σ], q.IsPrime → q.height = 1 →
        single u 1 ∉ q → ∃ s ∉ q, s • ω ∈ integralForms k k[dualMonoid σ] K d) := by
  let := (mapDomainRingHom k (dualMonoid σ).subtype).toAlgebra
  have : IsLocalization.Away (single u 1 : k[dualMonoid σ]) k[M] :=
    isLocalizationAway_of_mem_positiveCharacters hσ hu
  have : IsScalarTower k[dualMonoid σ] k[M] K :=
    .of_algebraMap_eq (algebraMap_eq_of_forall_single (dualMonoid σ).subtype hi)
  have : IsScalarTower k k[dualMonoid σ] k[M] := .of_algebraMap_eq fun c ↦ by
    change _ = mapDomain _ (single 0 c)
    simp
  rw [← isRegularInHeightOne_torus_iff]
  exact ⟨fun h ↦ h.of_isLocalization (.powers (single u 1)),
    fun h q hq hq1 hqu ↦ h.exists_smul_mem_of_notMem hq hq1 hqu⟩

/-- The same for the half-space of a ray generator `j` and an element `u` that is zero on `j` and
positive on the other ray generators. -/
private theorem supportedForms_pos_of_isRegularInHeightOne {j : Dual ℤ M} (hj : IsRayGenerator σ j)
    {u : dualMonoid σ} (hu : j u = 0) (hpos : ∀ i, IsRayGenerator σ i → i ≠ j → 0 < i (u : M)) :
    (IsRegularInHeightOne k k[dualMonoid σ] ω → ω ∈ supportedForms k K b {u | 0 < j u}) ∧
      (ω ∈ supportedForms k K b {u | 0 < j u} → ∀ q : Ideal k[dualMonoid σ], q.IsPrime →
        q.height = 1 → single u 1 ∉ q →
          ∃ s ∉ q, s • ω ∈ integralForms k k[dualMonoid σ] K d) := by
  have hle : dualMonoid σ ≤ halfSpace j := fun v hv ↦ hσ.mem_dualMonoid_iff.1 hv j hj
  let := (mapDomainRingHom k (AddSubmonoid.inclusion hle)).toAlgebra
  have : IsLocalization.Away (single u 1 : k[dualMonoid σ]) k[halfSpace j] :=
    isLocalizationAway_halfSpace hσ hle hu hpos
  let : Algebra k[halfSpace j] K :=
    ((algebraMap k[M] K).comp (mapDomainRingHom k (halfSpace j).subtype)).toAlgebra
  have : IsScalarTower k k[halfSpace j] K := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k k[M] K]
    change _ = algebraMap k[M] K (mapDomain _ (single 0 c))
    simp
  have : IsScalarTower k[dualMonoid σ] k[halfSpace j] K := .of_algebraMap_eq fun x ↦ by
    rw [algebraMap_eq_of_forall_single (dualMonoid σ).subtype hi]
    exact congrArg (algebraMap k[M] K) (congr($(mapDomainRingHom_comp (R := k) (halfSpace j).subtype
      (AddSubmonoid.inclusion hle)) x))
  have : IsScalarTower k k[dualMonoid σ] k[halfSpace j] := .of_algebraMap_eq fun c ↦ by
    change _ = mapDomain _ (single 0 c)
    simp
  rw [← isRegularInHeightOne_halfSpace_iff b hj.ne_zero fun n ↦ by
    change algebraMap k[M] K (mapDomain _ (single n 1)) = _
    simp [coe_character]]
  exact ⟨fun h ↦ h.of_isLocalization (.powers (single u 1)),
    fun h q hq hq1 hqu ↦ h.exists_smul_mem_of_notMem hq hq1 hqu⟩

/-- **The forms on an affine toric variety** [Dan78, Proposition 4.3], in the top degree: the forms
that are regular in height one on $k[σ^∨ ∩ M]$ are the $f β$ with exponents of `f` in the interior
of the dual cone.  They are the forms that are regular on the torus and on the half-spaces of the
ray generators. -/
theorem isRegularInHeightOne_dualMonoid_iff [Archimedean F] :
    IsRegularInHeightOne k k[dualMonoid σ] ω ↔ ω ∈ supportedForms k K b (positiveCharacters σ) := by
  rw [mem_supportedForms_positiveCharacters_iff]
  have hray {j} (hj : IsRayGenerator σ j) : ∃ u : dualMonoid σ, j u = 0 ∧
      ∀ i, IsRayGenerator σ i → i ≠ j → 0 < i (u : M) := by
    obtain ⟨u, hu, hpos⟩ := hσ.exists_eq_zero_and_pos hj
    refine ⟨⟨u, hσ.mem_dualMonoid_iff.2 fun i hi ↦ ?_⟩, hu, hpos⟩
    rcases eq_or_ne i j with rfl | h
    exacts [hu.ge, (hpos i hi h).le]
  refine ⟨fun h ↦ ⟨?_, fun j hj ↦ ?_⟩, fun ⟨h, h'⟩ q hq hq1 ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hσ.nonempty_positiveCharacters
    exact (supportedForms_univ_of_isRegularInHeightOne hσ hi b
      (u := ⟨u, positiveCharacters_subset_dualMonoid hσ hu⟩) hu).1 h
  · obtain ⟨u, hu, hpos⟩ := hray hj
    exact (supportedForms_pos_of_isRegularInHeightOne hσ hi b hj hu hpos).1 h
  · rcases exists_single_notMem_or_exists_isRayGenerator hσ hq hq1 with ⟨u, hu, huq⟩ | ⟨j, hj, hjq⟩
    · exact (supportedForms_univ_of_isRegularInHeightOne hσ hi b hu).2 h q hq hq1 huq
    · obtain ⟨u, hu, hpos⟩ := hray hj
      exact (supportedForms_pos_of_isRegularInHeightOne hσ hi b hj hu hpos).2 (h' j hj) q hq hq1
        (hjq u hu)

end Cover

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The forms $χ^u β$ for `u` in `M` are linearly independent over `k`. -/
theorem linearIndependent_character_smul_torusForm (b : Basis (Fin d) ℤ M) :
    LinearIndependent k fun u : M ↦ (character k K u : K) • torusForm k K b := by
  let F : k[M] →ₗ[k] ⋀[K]^d Ω[K⁄k] :=
    ((LinearMap.toSpanSingleton K _ (torusForm k K b)).restrictScalars k).comp
      (IsScalarTower.toAlgHom k k[M] K).toLinearMap
  have hF : Function.Injective F :=
    (smul_left_injective K (torusForm_ne_zero k K b)).comp (IsFractionRing.injective k[M] K)
  have := (AddMonoidAlgebra.basis M k).linearIndependent.map' F (LinearMap.ker_eq_bot.2 hF)
  convert this with u
  simp [F, coe_character]

/-- The forms of top degree that are regular in height one on a ring `A` isomorphic to
$k[σ^∨ ∩ M]$ are the `k`-linear span of the $χ^u β$ for `u` in the interior of the dual cone. -/
theorem isRegularInHeightOne_iff_mem_span_of_ringEquiv [Archimedean F] (hσ : IsRationalCone σ)
    (b : Basis (Fin d) ℤ M) {A : Type u} [CommRing A] [Algebra k A] [Algebra A K]
    [IsScalarTower k A K] (e : k[dualMonoid σ] ≃+* A)
    (he : ∀ x, algebraMap A K (e x) =
      algebraMap k[M] K (mapDomainRingHom k (dualMonoid σ).subtype x)) (ω : ⋀[K]^d Ω[K⁄k]) :
    IsRegularInHeightOne k A ω ↔ ω ∈ Submodule.span k
      ((fun u ↦ (character k K u : K) • torusForm k K b) '' positiveCharacters σ) := by
  let : Algebra k[dualMonoid σ] K :=
    ((algebraMap k[M] K).comp (mapDomainRingHom k (dualMonoid σ).subtype)).toAlgebra
  have : IsScalarTower k k[dualMonoid σ] K := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k k[M] K]
    change _ = algebraMap k[M] K (mapDomain _ (single 0 c))
    simp
  have hi (u : dualMonoid σ) :
      algebraMap k[dualMonoid σ] K (single u 1) = character k K (u : M) := by
    change algebraMap k[M] K (mapDomain _ (single u 1)) = _
    simp [coe_character]
  exact ⟨fun h ↦ (isRegularInHeightOne_dualMonoid_iff hσ hi b).1
      (h.of_ringEquiv e.symm fun r ↦ by
        rw [← e.apply_symm_apply r, he, RingEquiv.symm_apply_apply]; rfl),
    fun h ↦ ((isRegularInHeightOne_dualMonoid_iff hσ hi b).2 h).of_ringEquiv e he⟩

/-- The forms of top degree on the affine toric variety of a rational cone `σ` that are regular in
codimension one have the forms $χ^u β$ as a `k`-basis, for the `u` in `M` with $⟨u, w⟩ ≥ 1$ for all
ray generators `w` of `σ` [Dan78, Proposition 4.3].  Their linear independence is
`DCAG.Toric.linearIndependent_character_smul_torusForm`. -/
theorem isRegularInHeightOne_iff_mem_span [Archimedean F] (hσ : IsRationalCone σ)
    (b : Basis (Fin d) ℤ M) (ω : ⋀[K]^d Ω[K⁄k]) :
    IsRegularInHeightOne k (monoidSubalgebra k (dualMonoid σ)) ω ↔
      ω ∈ Submodule.span k
        ((fun u ↦ (character k K u : K) • torusForm k K b) '' positiveCharacters σ) :=
  isRegularInHeightOne_iff_mem_span_of_ringEquiv hσ b
    (monoidSubalgebraEquiv k (dualMonoid σ)).toRingEquiv (fun _ ↦ rfl) ω

end DCAG.Toric
