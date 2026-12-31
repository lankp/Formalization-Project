/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.Kaehler.RegularInHeightOne
public import SchemeTheory.ToricSchemes.HalfSpace
public import SchemeTheory.ToricSchemes.TorusForm

import Preliminaries.CommutativeAlgebra.LinearAlgebra.FreeModule.LinearForm
import Preliminaries.CommutativeAlgebra.Localization.FractionRingOfLocalization
import Preliminaries.CommutativeAlgebra.MonoidAlgebra.UniqueFactorization
import SchemeTheory.Divisors.InvertiblePullbackFlat.NormalDomain
import SchemeTheory.ToricSchemes.MonoidRing

/-!
# Forms on the torus and on a half-space

Let `K` be the fraction field of $k[M]$ for a lattice `M` and
$β = \operatorname{dlog} χ^{u_1} ∧ … ∧ \operatorname{dlog} χ^{u_d}$ for a basis of `M`.  This file
describes the forms of degree `d` that are regular in height one on the torus and on the affine
variety of a half-space of `M`.

## Main definitions

* `DCAG.Toric.supportedForms`: the forms $g β$ with exponents of `g` in a set.

## Main results

* `DCAG.Toric.isRegularInHeightOne_torus_iff`: on the torus they are the $g β$ with `g` in $k[M]$.
* `DCAG.Toric.isRegularInHeightOne_halfSpace_iff`: on the half-space $w ≥ 0$ they are the $g β$
  with exponents of `g` in $w > 0$.

## References

* [Dan78] V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys 33 (1978), 97–154.

## Tags

toric variety, differential form, half-space
-/

@[expose] public section

open Module AddMonoidAlgebra KaehlerDifferential

universe u

namespace DCAG.Toric

section Supported

variable (k K : Type u) [Field k] [Field K] {M : Type u} [AddCommGroup M] [Algebra k[M] K]
  [Algebra k K] {d : ℕ}

/-- The forms $g β$ for the elements `g` of $k[M]$ with exponents in a set `P`: the span of the
forms $χ^u β$ for `u` in `P`. -/
noncomputable def supportedForms (b : Basis (Fin d) ℤ M) (P : Set M) :
    Submodule k (⋀[K]^d Ω[K⁄k]) :=
  Submodule.span k ((fun u ↦ (character k K u : K) • torusForm k K b) '' P)

variable {k K} in
/-- The forms with exponents in a smaller set. -/
theorem supportedForms_mono (b : Basis (Fin d) ℤ M) {P Q : Set M} (h : P ⊆ Q) :
    supportedForms k K b P ≤ supportedForms k K b Q :=
  Submodule.span_mono (Set.image_mono h)

/-- The elements of `supportedForms` are the forms $g β$ with exponents of `g` in `P`. -/
theorem mem_supportedForms_iff [IsScalarTower k k[M] K] {b : Basis (Fin d) ℤ M} {P : Set M}
    {ω : ⋀[K]^d Ω[K⁄k]} :
    ω ∈ supportedForms k K b P ↔ ∃ g : k[M], (g.coeff.support : Set M) ⊆ P ∧
      algebraMap k[M] K g • torusForm k K b = ω := by
  let F : k[M] →ₗ[k] ⋀[K]^d Ω[K⁄k] :=
    ((LinearMap.toSpanSingleton K _ (torusForm k K b)).restrictScalars k).comp
      (IsScalarTower.toAlgHom k k[M] K).toLinearMap
  have h : supportedForms k K b P = (AddMonoidAlgebra.supported k k P).map F := by
    rw [supported_eq_span_single, Submodule.map_span, supportedForms, Set.image_image]
    exact congrArg (Submodule.span k) (Set.image_congr fun u _ ↦ rfl)
  rw [h]
  exact Submodule.mem_map

variable {k K} {N : Type u} [AddCommMonoid N] [Algebra k[N] K] [IsScalarTower k k[N] K]

/-- If the set `P` is stable under the monoid `N` over `M`, then the forms with exponents in `P` are
a module over $k[N]$. -/
private theorem smul_mem_supportedForms {b : Basis (Fin d) ℤ M} (i : N →+ M)
    (hi : ∀ n, algebraMap k[N] K (single n 1) = character k K (i n)) {P : Set M}
    (hadd : ∀ n, ∀ u ∈ P, i n + u ∈ P) (a : k[N]) {η : ⋀[K]^d Ω[K⁄k]}
    (hη : η ∈ supportedForms k K b P) : a • η ∈ supportedForms k K b P := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_smul]; exact zero_mem _
  | add x y hx hy => rw [add_smul]; exact add_mem hx hy
  | single n c =>
    have : single n c = c • single n (1 : k) := by simp
    rw [this, smul_assoc]
    refine Submodule.smul_mem _ _ ?_
    induction hη using Submodule.span_induction with
    | mem η h =>
      obtain ⟨u, hu, rfl⟩ := h
      rw [← algebraMap_smul K (single n (1 : k)), hi, smul_smul, ← Units.val_mul,
        ← character_add]
      exact Submodule.subset_span ⟨_, hadd n u hu, rfl⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

/-- Let `N` be a monoid over `M`, and let the set `P` be stable under `N` and contain the sums
$v_1 + ⋯ + v_d$ of linearly independent elements of `N`.  Then the forms of the ring $k[N]$ are of
the form $g β$ with exponents of `g` in `P`. -/
theorem integralForms_le_supportedForms (b : Basis (Fin d) ℤ M) (i : N →+ M)
    (hi : ∀ n, algebraMap k[N] K (single n 1) = character k K (i n)) {P : Set M}
    (hadd : ∀ n, ∀ u ∈ P, i n + u ∈ P)
    (hP : ∀ v : Fin d → N, b.det (i ∘ v) ≠ 0 → ∑ j, i (v j) ∈ P) :
    (KaehlerDifferential.integralForms k k[N] K d).restrictScalars k ≤ supportedForms k K b P := by
  intro ω hω
  rw [Submodule.restrictScalars_mem, KaehlerDifferential.integralForms_eq_span] at hω
  induction hω using Submodule.span_induction with
  | mem ω h =>
    obtain ⟨a, rfl⟩ := h
    let D : k[N] →ₗ[k] Ω[K⁄k] := (KaehlerDifferential.D k K).toLinearMap.comp
      (IsScalarTower.toAlgHom k k[N] K).toLinearMap
    let f : MultilinearMap k (fun _ : Fin d ↦ k[N]) (_ ⧸ supportedForms k K b P) :=
      (supportedForms k K b P).mkQ.compMultilinearMap
        (((exteriorPower.ιMulti K d).toMultilinearMap.restrictScalars k).compLinearMap fun _ ↦ D)
    have hf : f = 0 := by
      refine Module.Basis.ext_multilinear (fun _ ↦ AddMonoidAlgebra.basis N k) fun v ↦ ?_
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      have h : ((exteriorPower.ιMulti K d).toMultilinearMap.restrictScalars k).compLinearMap
          (fun _ ↦ D) (fun j ↦ AddMonoidAlgebra.basis N k (v j)) = exteriorPower.ιMulti K d
            fun j ↦ KaehlerDifferential.D k K (character k K (i (v j))) := by
        change exteriorPower.ιMulti K d (fun j ↦ D (AddMonoidAlgebra.basis N k (v j))) = _
        refine congrArg _ (funext fun j ↦ ?_)
        rw [← hi]
        simp [D]
      rw [h, ιMulti_D_character, ιMulti_dlogCharacter k K b fun j ↦ i (v j)]
      by_cases h0 : b.det (i ∘ v) = 0
      · change _ • b.det (i ∘ v) • _ ∈ _
        rw [h0, zero_smul, smul_zero]; exact zero_mem _
      · rw [smul_comm, ← Int.cast_smul_eq_zsmul k]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hP v h0, rfl⟩)
    exact (Submodule.Quotient.mk_eq_zero _).1 congr($hf a)
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact smul_mem_supportedForms i hi hadd a hx

end Supported

variable {k K : Type u} [Field k] [Field K] {M : Type u} [AddCommGroup M] [Algebra k[M] K]
  [Algebra k K] [IsScalarTower k k[M] K] [IsFractionRing k[M] K] {d : ℕ}

/-- Vectors in a hyperplane have determinant zero. -/
theorem det_eq_zero_of_forall_eq_zero (b : Basis (Fin d) ℤ M) {j : Dual ℤ M} (hj : j ≠ 0)
    {v : Fin d → M} (hv : ∀ i, j (v i) = 0) : b.det v = 0 := by
  by_contra h
  rw [Basis.det_apply] at h
  refine hj (b.ext fun i ↦ ?_)
  have h1 : (fun i ↦ j (b i)) = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero h (funext fun i ↦ ?_)
    have := hv i
    rw [← b.sum_repr (v i), map_sum] at this
    simpa [Matrix.vecMul, dotProduct, Basis.toMatrix_apply, mul_comm] using this
  exact congrFun h1 i

omit [IsFractionRing k[M] K] in
/-- A homomorphism from $k[N]$ to `K` that sends `n` to the character of the image of `n` in `M`
factors through $k[M]$. -/
theorem algebraMap_eq_of_forall_single {N : Type*} [AddCommMonoid N] [Algebra k[N] K]
    [IsScalarTower k k[N] K] (i : N →+ M)
    (hi : ∀ n, algebraMap k[N] K (single n 1) = character k K (i n)) (f : k[N]) :
    algebraMap k[N] K f = algebraMap k[M] K (mapDomainRingHom k i f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single n c =>
    have h1 : single n c = algebraMap k k[N] c * single n 1 := by simp [single_mul_single]
    have h2 : mapDomainRingHom k i (single n c) = algebraMap k k[M] c * single (i n) 1 := by
      simp [single_mul_single]
    rw [h1, map_mul, hi, ← IsScalarTower.algebraMap_apply, ← h1, h2, map_mul,
      ← IsScalarTower.algebraMap_apply, coe_character]

omit [AddCommGroup M] [Algebra k[M] K] [Algebra k K] [IsScalarTower k k[M] K]
  [IsFractionRing k[M] K] in
/-- The multiples of `v` correspond to the powers of $χ^v$. -/
theorem map_multiples_eq_powers {N : Type*} [AddCommMonoid N] (v : N) :
    (AddSubmonoid.toSubmonoid (AddSubmonoid.multiples v)).map (of k N) =
      Submonoid.powers (single v 1) := by
  ext x
  constructor
  · rintro ⟨_, ⟨n, hn⟩, rfl⟩
    exact ⟨n, by simp [single_pow, of_apply, ← hn]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨Multiplicative.ofAdd (n • v), ⟨n, rfl⟩, by simp [single_pow, of_apply]⟩

/-- Let `u` be an element of a submonoid `S` of `M` whose multiples move every element of `M` into
`S`.  Then $k[M]$ is the localization of $k[S]$ at $χ^u$. -/
theorem isLocalizationAway_addMonoidAlgebra {S : AddSubmonoid M} {u : M} (hu : u ∈ S)
    (h : ∀ x, ∃ n : ℕ, x + n • u ∈ S) :
    letI := (mapDomainRingHom k S.subtype).toAlgebra
    IsLocalization.Away (single ⟨u, hu⟩ 1 : k[S]) k[M] := by
  let v : S := ⟨u, hu⟩
  have h := isLocalization_mapDomain (R := k) S.subtype Subtype.val_injective
    (AddSubmonoid.multiples v) (fun _ _ ↦ AddGroup.isAddUnit _) fun x ↦ by
      obtain ⟨n, hn⟩ := h x
      exact ⟨⟨_, hn⟩, _, ⟨n, rfl⟩, by simp [v]⟩
  rwa [map_multiples_eq_powers] at h

/-- Under the hypotheses of `isLocalizationAway_addMonoidAlgebra` the rings $k[S]$ and $k[M]$ have
the same fraction field. -/
theorem isFractionRing_addMonoidAlgebra [Module.Free ℤ M] [Module.Finite ℤ M] {S : AddSubmonoid M}
    [Algebra k[S] K] [IsScalarTower k k[S] K]
    (hi : ∀ n, algebraMap k[S] K (single n 1) = character k K (n : M)) {u : M} (hu : u ∈ S)
    (h : ∀ x, ∃ n : ℕ, x + n • u ∈ S) : IsFractionRing k[S] K := by
  have := isDomain_addMonoidAlgebra_addSubmonoid (k := k) S
  have hmap := algebraMap_eq_of_forall_single S.subtype hi
  have : FaithfulSMul k[S] K := (faithfulSMul_iff_algebraMap_injective _ _).2 <| by
    rw [funext hmap]
    exact (IsFractionRing.injective k[M] K).comp (mapDomain_subtype_injective _)
  let := (mapDomainRingHom k S.subtype).toAlgebra
  have := isLocalizationAway_addMonoidAlgebra (k := k) hu h
  have : IsScalarTower k[S] k[M] K := .of_algebraMap_eq hmap
  exact .of_isLocalization_of_isFractionRing (B := k[M]) (.powers (single ⟨u, hu⟩ 1))

/-- Let `A` be a Noetherian normal domain with fraction field `K` whose forms of degree `d` are
multiples of `η`, a basis of the forms of `K`.  Then the forms that are regular in height one on `A`
are multiples of `η`. -/
private theorem mem_span_singleton_of_isRegularInHeightOne {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra k A] [Algebra A K] [IsScalarTower k A K]
    [IsFractionRing A K] {η : ⋀[K]^d Ω[K⁄k]} (hη : η ≠ 0) (hη' : ∀ ω, ∃ x : K, x • η = ω)
    (hle : integralForms k A K d ≤ Submodule.span A {η}) {ω : ⋀[K]^d Ω[K⁄k]}
    (h : IsRegularInHeightOne k A ω) : ω ∈ Submodule.span A {η} := by
  obtain ⟨x, rfl⟩ := hη' ω
  obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective A x
  have hc0 : algebraMap A K c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  obtain ⟨f, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.mem_span_singleton_of_forall_height_one
    (x := a) (nonZeroDivisors.ne_zero hc) fun q hq hq1 ↦ by
      obtain ⟨s, hs, hsω⟩ := h q hq hq1
      obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 (hle hsω)
      refine ⟨y, s, hs, IsFractionRing.injective A K ?_⟩
      rw [← algebraMap_smul K y, ← algebraMap_smul K s, smul_smul] at hy
      rw [map_mul, map_mul, smul_left_injective K hη hy]
      field_simp)
  refine Submodule.mem_span_singleton.2 ⟨f, ?_⟩
  rw [map_mul, mul_div_cancel_left₀ _ hc0, algebraMap_smul]

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The forms that are regular in height one on the torus are the $g β$ with `g` in $k[M]$. -/
theorem isRegularInHeightOne_torus_iff (b : Basis (Fin d) ℤ M) {ω : ⋀[K]^d Ω[K⁄k]} :
    IsRegularInHeightOne k k[M] ω ↔ ω ∈ supportedForms k K b Set.univ := by
  refine ⟨fun h ↦ ?_, fun h q hq _ ↦ ⟨1, (Ideal.ne_top_iff_one q).1 hq.ne_top, ?_⟩⟩
  · have := AddMonoidAlgebra.isDomain k M
    have := AddMonoidAlgebra.uniqueFactorizationMonoid k M
    have : IsNoetherianRing k[M] := by
      have : AddMonoid.FG M := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
      exact Algebra.FiniteType.isNoetherianRing k _
    have hle : integralForms k k[M] K d ≤ Submodule.span k[M] {torusForm k K b} := fun η hη ↦ by
      obtain ⟨g, -, rfl⟩ := (mem_supportedForms_iff k K).1 (integralForms_le_supportedForms b
        (AddMonoidHom.id M) (fun _ ↦ rfl) (P := Set.univ) (fun _ _ _ ↦ trivial) (fun _ _ ↦ trivial)
          hη)
      exact Submodule.mem_span_singleton.2 ⟨g, (algebraMap_smul K g _).symm⟩
    obtain ⟨g, rfl⟩ := Submodule.mem_span_singleton.1 (mem_span_singleton_of_isRegularInHeightOne
      (torusForm_ne_zero k K b) (exists_smul_torusForm k K b) hle h)
    exact (mem_supportedForms_iff k K).2 ⟨g, Set.subset_univ _, algebraMap_smul K g _⟩
  · have hle : supportedForms k K b Set.univ ≤ (integralForms k k[M] K d).restrictScalars k := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, -, rfl⟩
      exact character_smul_torusForm_mem_integralForms_of_forall_mem k K b k[M]
        (fun v ↦ ⟨single v 1, rfl⟩) u
    exact (one_smul k[M] ω).symm ▸ hle h

omit [IsScalarTower k k[M] K] [IsFractionRing k[M] K] [Module.Free ℤ M]
  [Module.Finite ℤ M] in
/-- The forms of the ring of a half space `j ≥ 0` are of the form $g β$ with exponents of `g` in
`j > 0`. -/
private theorem integralForms_halfSpace_le_supportedForms (b : Basis (Fin d) ℤ M) {j : Dual ℤ M}
    (hj : j ≠ 0) [Algebra k[halfSpace j] K] [IsScalarTower k k[halfSpace j] K]
    (hi : ∀ n, algebraMap k[halfSpace j] K (single n 1) = character k K (n : M)) :
    (integralForms k k[halfSpace j] K d).restrictScalars k ≤
      supportedForms k K b {u | 0 < j u} := by
  refine integralForms_le_supportedForms b (halfSpace j).subtype hi (fun n u hu ↦ ?_)
    fun v hv ↦ ?_
  · have : 0 ≤ j n := n.2
    have hu : 0 < j u := hu
    change 0 < j (n + u)
    rw [map_add]; lia
  · change 0 < j (∑ i, (v i : M))
    rw [map_sum]
    refine (Finset.sum_nonneg fun i _ ↦ (v i).2).lt_of_ne' fun h0 ↦ hv ?_
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (v i).2).1 h0
    exact det_eq_zero_of_forall_eq_zero b hj fun i ↦ h0 i (Finset.mem_univ i)

omit [IsScalarTower k k[M] K] [IsFractionRing k[M] K] in
/-- The forms $g β$ with exponents of `g` in $w > 0$ are the multiples of $χ^v β$ over the ring of
the half-space $w ≥ 0$, for an element `v` with the least positive value. -/
private theorem exists_supportedForms_eq_span (b : Basis (Fin d) ℤ M) {w : Dual ℤ M} (hw : w ≠ 0)
    [Algebra k[halfSpace w] K] [IsScalarTower k k[halfSpace w] K]
    (hi : ∀ n, algebraMap k[halfSpace w] K (single n 1) = character k K (n : M)) :
    ∃ v, 0 < w v ∧ supportedForms k K b {u | 0 < w u} = (Submodule.span k[halfSpace w]
      {(character k K v : K) • torusForm k K b}).restrictScalars k := by
  obtain ⟨n, b', hpos, hzero⟩ := Module.exists_basis_forall_succ_eq_zero hw
  have hle (u : M) (hu : 0 < w u) : u - b' 0 ∈ halfSpace w := by
    rw [mem_halfSpace, map_sub, sub_nonneg]
    refine Int.le_of_dvd hu ?_
    rw [← b'.sum_repr u, map_sum, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, hzero i, smul_zero], add_zero, map_smul]
    exact dvd_mul_left _ _
  refine ⟨b' 0, hpos, le_antisymm (Submodule.span_le.2 ?_) fun ξ hξ ↦ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine Submodule.mem_span_singleton.2 ⟨single ⟨_, hle u hu⟩ 1, ?_⟩
    rw [← algebraMap_smul K, hi, smul_smul, ← Units.val_mul, ← character_add, sub_add_cancel]
  · obtain ⟨g, rfl⟩ := Submodule.mem_span_singleton.1 hξ
    refine smul_mem_supportedForms (halfSpace w).subtype hi (fun n u hu ↦ ?_) g
      (Submodule.subset_span ⟨b' 0, hpos, rfl⟩)
    exact (add_pos_of_nonneg_of_pos n.2 hu).trans_eq (map_add w _ _).symm

/-- **The forms on a half-space** [Dan78, Lemma 4.3.1], in the top degree: the forms that are
regular in height one on the ring of the half-space $w ≥ 0$ are the $g β$ with exponents of `g` in
$w > 0$. -/
theorem isRegularInHeightOne_halfSpace_iff (b : Basis (Fin d) ℤ M) {w : Dual ℤ M} (hw : w ≠ 0)
    [Algebra k[halfSpace w] K] [IsScalarTower k k[halfSpace w] K]
    (hi : ∀ n, algebraMap k[halfSpace w] K (single n 1) = character k K (n : M))
    {ω : ⋀[K]^d Ω[K⁄k]} :
    IsRegularInHeightOne k k[halfSpace w] ω ↔ ω ∈ supportedForms k K b {u | 0 < w u} := by
  refine ⟨fun h ↦ ?_, fun h q hq _ ↦ ⟨1, (Ideal.ne_top_iff_one q).1 hq.ne_top, ?_⟩⟩
  · obtain ⟨v, hv, hspan⟩ := exists_supportedForms_eq_span (K := K) b hw hi
    have := isDomain_addMonoidAlgebra_addSubmonoid (k := k) (halfSpace w)
    have := isNoetherianRing_halfSpace (k := k) w
    have := isIntegrallyClosed_addMonoidAlgebra (S := halfSpace w) (w := fun _ : Unit ↦ w) k
      (by simp [mem_halfSpace])
    have hn (x : M) : x + (w x).natAbs • v ∈ halfSpace w := by
      have h1 : ((w x).natAbs : ℤ) ≤ (w x).natAbs * w v := le_mul_of_one_le_right (by lia) hv
      rw [mem_halfSpace, map_add, map_nsmul, nsmul_eq_mul]
      lia
    have := isFractionRing_addMonoidAlgebra hi (u := v) hv.le fun x ↦ ⟨_, hn x⟩
    rw [hspan]
    refine mem_span_singleton_of_isRegularInHeightOne
      (smul_ne_zero (Units.ne_zero _) (torusForm_ne_zero k K b)) (fun ξ ↦ ?_)
      (fun ξ hξ ↦ hspan.le (integralForms_halfSpace_le_supportedForms b hw hi hξ)) h
    obtain ⟨x, rfl⟩ := exists_smul_torusForm k K b ξ
    exact ⟨x * ↑(character k K v)⁻¹, by simp [smul_smul]⟩
  · have hle : supportedForms k K b {u | 0 < w u} ≤
        (integralForms k k[halfSpace w] K d).restrictScalars k := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      exact character_smul_torusForm_mem_integralForms_of_pos k K b k[halfSpace w]
        (fun v hv ↦ ⟨single ⟨v, hv⟩ 1, hi _⟩) hu
    exact (one_smul k[halfSpace w] ω).symm ▸ hle h

end DCAG.Toric
