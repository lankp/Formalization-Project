/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Trace.Quotient
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.Different

/-!
# The different at a prime of a finite algebra

## Main results

* `exists_forall_trace_eq_and_addVal_add_one_eq`: the trace of a finite algebra over a Noetherian
  domain, compared with a generator of the linear forms, near a prime where both rings are discrete
  valuation rings.
-/

public section

open IsLocalRing IsDiscreteValuationRing DCAG.DiscreteValuationRing.Ramification

section Localization

variable {A B C D : Type*} [CommRing B] [CommRing A] [Algebra B A] (M : Submonoid B)
  [IsLocalization M A] [CommRing C] [Algebra B C] [CommRing D] [Algebra C D]
  [IsLocalization (Algebra.algebraMapSubmonoid C M) D] [Algebra A D] [Algebra B D]
  [IsScalarTower B C D] [IsScalarTower B A D]

/-- A linear form on a localization of `C` comes from one on `C`, up to a denominator. -/
private theorem exists_smul_eq_algebraMap [Module.FinitePresentation B C] (f : D →ₗ[A] A) :
    ∃ s ∈ M, ∃ g : C →ₗ[B] B, ∀ c, algebraMap B A s * f (algebraMap C D c) =
      algebraMap B A (g c) := by
  let F := IsLocalizedModule.map M (IsScalarTower.toAlgHom B C D).toLinearMap
    (Algebra.linearMap B A)
  obtain ⟨⟨g, s⟩, h⟩ := IsLocalizedModule.surj M F (f.restrictScalars B)
  refine ⟨s, s.2, g, fun c ↦ ?_⟩
  have h1 := LinearMap.congr_fun h (algebraMap C D c)
  have h2 : F g (algebraMap C D c) = algebraMap B A (g c) := IsLocalizedModule.map_apply M
    (IsScalarTower.toAlgHom B C D).toLinearMap (Algebra.linearMap B A) g c
  rw [h2] at h1
  rw [← Algebra.smul_def]
  exact h1

include M in
/-- A linear form on a localization of `C` is determined by its values on `C`. -/
private theorem linearMap_ext {f g : D →ₗ[A] A}
    (h : ∀ c, f (algebraMap C D c) = g (algebraMap C D c)) : f = g := by
  refine LinearMap.ext fun d ↦ ?_
  obtain ⟨c, ⟨_, s, hs, rfl⟩, rfl⟩ :=
    IsLocalization.exists_mk'_eq (Algebra.algebraMapSubmonoid C M) d
  have hu := IsLocalization.map_units A (⟨s, hs⟩ : M)
  refine hu.mul_left_cancel ?_
  have h1 : algebraMap B A s • IsLocalization.mk' D c
      (⟨algebraMap B C s, s, hs, rfl⟩ : Algebra.algebraMapSubmonoid C M) = algebraMap C D c := by
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B C D,
      mul_comm]
    exact IsLocalization.mk'_spec D c _
  rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, h1, h]

include M in
/-- A linear form on `C` extends to a localization. -/
private theorem exists_linearMap_apply_algebraMap (l : C →ₗ[B] B) :
    ∃ l' : D →ₗ[A] A, ∀ c, l' (algebraMap C D c) = algebraMap B A (l c) :=
  ⟨IsLocalizedModule.mapExtendScalars M (IsScalarTower.toAlgHom B C D).toLinearMap
    (Algebra.linearMap B A) A l, fun c ↦ IsLocalizedModule.map_apply M
    (IsScalarTower.toAlgHom B C D).toLinearMap (Algebra.linearMap B A) l c⟩

/-- If `l` generates the linear forms on `C` near the prime `q`, then its extension `l'` generates
the linear forms on a localization of `C` near `q`. -/
private theorem exists_forall_eq_of_forall_exists [Module.FinitePresentation B C] {q : Ideal C}
    [q.IsPrime] (hq : Algebra.algebraMapSubmonoid C M ≤ q.primeCompl) {l : C →ₗ[B] B}
    (hl : ∀ f : C →ₗ[B] B, ∃ v ∉ q, ∃ b, ∀ x, f (v * x) = l (b * x)) {l' : D →ₗ[A] A}
    (hl' : ∀ c, l' (algebraMap C D c) = algebraMap B A (l c)) (f : D →ₗ[A] A) :
    ∃ v ∉ q, ∃ b : C, ∀ x, f (algebraMap C D v * x) = l' (algebraMap C D b * x) := by
  obtain ⟨s, hs, g, hg⟩ := exists_smul_eq_algebraMap (A := A) (C := C) (D := D) M f
  obtain ⟨v, hv, b, hb⟩ := hl g
  refine ⟨algebraMap B C s * v, q.primeCompl.mul_mem (hq ⟨s, hs, rfl⟩) hv, b, ?_⟩
  have h := linearMap_ext (A := A) (D := D) M
    (f := f.comp (LinearMap.mulLeft A (algebraMap C D (algebraMap B C s * v))))
    (g := l'.comp (LinearMap.mulLeft A (algebraMap C D b))) fun c ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [← map_mul, ← map_mul, hl', ← hb, ← hg, mul_assoc, map_mul _ (algebraMap B C s),
        ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B A D,
        ← Algebra.smul_def, map_smul, smul_eq_mul]
  exact fun x ↦ LinearMap.congr_fun h x

end Localization

section Trace

variable {A B C D K L : Type*} [CommRing B] [IsDomain B] [CommRing A] [Algebra B A]
  (M : Submonoid B) [IsLocalization M A] [CommRing C] [Algebra B C] [CommRing D] [Algebra C D]
  [IsLocalization (Algebra.algebraMapSubmonoid C M) D] [Algebra A D] [Algebra B D]
  [IsScalarTower B C D] [IsScalarTower B A D] [Module.Free A D] [Module.Finite A D]
  [Field K] [Algebra B K] [IsFractionRing B K] [CommRing L] [Algebra K L] [Algebra C L]
  [Algebra B L] [IsScalarTower B K L] [IsScalarTower B C L] [Algebra A K] [IsScalarTower B A K]
  [IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors B)) L]

omit [Module.Free A D] [Module.Finite A D] [Algebra B L] [IsScalarTower B C L] in
/-- The localization `L` of `C` at the nonzero elements of `B` is that of `D` at the nonzero
elements of `A`. -/
private theorem isLocalization_algebraMapSubmonoid_nonZeroDivisors [Nontrivial A] [Algebra D L]
    [IsScalarTower C D L] (hS : Algebra.algebraMapSubmonoid C M ≤
      Algebra.algebraMapSubmonoid C (nonZeroDivisors B)) :
    IsLocalization (Algebra.algebraMapSubmonoid D (nonZeroDivisors A)) L := by
  have := IsLocalization.isLocalization_of_submonoid_le D L _ _ hS
  have h (b : B) : algebraMap C D (algebraMap B C b) = algebraMap A D (algebraMap B A b) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  refine IsLocalization.isLocalization_of_is_exists_mul_mem L
    ((Algebra.algebraMapSubmonoid C (nonZeroDivisors B)).map (algebraMap C D)) _ ?_ ?_
  · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, IsLocalization.map_nonZeroDivisors_le M A ⟨b, hb, rfl⟩, (h b).symm⟩
  · rintro ⟨_, a, ha, rfl⟩
    obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj M a
    refine ⟨algebraMap A D (algebraMap B A s), _, ⟨b, ?_, rfl⟩, ?_⟩
    · refine mem_nonZeroDivisors_of_ne_zero fun hb0 ↦ ?_
      rw [hb0, map_zero] at hb
      exact nonZeroDivisors.ne_zero ha ((IsLocalization.map_units A s).mul_left_eq_zero.1 hb)
    · rw [h, ← hb, map_mul, mul_comm]

include M in
/-- The trace of a localization of `C`, at elements of `C`. -/
private theorem trace_algebraMap_eq (hM : M ≤ nonZeroDivisors B) (c : C) :
    Algebra.trace K L (algebraMap C L c) =
      algebraMap A K (Algebra.trace A D (algebraMap C D c)) := by
  have : IsFractionRing A K := IsFractionRing.isFractionRing_of_isLocalization M A K hM
  have hS : Algebra.algebraMapSubmonoid C M ≤ Algebra.algebraMapSubmonoid C (nonZeroDivisors B) :=
    Set.image_mono hM
  let : Algebra D L := IsLocalization.localizationAlgebraOfSubmonoidLe D L _ _ hS
  have : IsScalarTower C D L := IsLocalization.localization_isScalarTower_of_submonoid_le D L _ _ hS
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := .of_algebraMap_eq' rfl
  have : IsScalarTower A D L := .of_algebraMap_eq' (IsLocalization.ringHom_ext M
    (RingHom.ext fun b ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        ← IsScalarTower.algebraMap_apply B A D, IsScalarTower.algebraMap_apply B C D,
        ← IsScalarTower.algebraMap_apply C D L, IsScalarTower.algebraMap_apply A K L,
        ← IsScalarTower.algebraMap_apply B A K, ← IsScalarTower.algebraMap_apply B K L,
        ← IsScalarTower.algebraMap_apply B C L]))
  have := (algebraMap A K).domain_nontrivial
  have : IsLocalization (Algebra.algebraMapSubmonoid D (nonZeroDivisors A)) L :=
    isLocalization_algebraMapSubmonoid_nonZeroDivisors M hS
  rw [IsScalarTower.algebraMap_apply C D L]
  exact Algebra.trace_localization A (nonZeroDivisors A) _

end Trace

section Intermediate

variable {C D B' : Type*} [CommRing C] [CommRing D] [Algebra C D] [CommRing B'] [IsLocalRing B']
  [Algebra C B'] [Algebra D B'] [IsScalarTower C D B'] (q : Ideal C) [q.IsPrime]
  [IsLocalization.AtPrime B' q]

/-- The maximal ideal of $C_q$ contracts to `q`, also through a localization `D` of `C`. -/
private theorem algebraMap_mem_comap_maximalIdeal_iff (c : C) :
    algebraMap C D c ∈ (maximalIdeal B').comap (algebraMap D B') ↔ c ∈ q := by
  rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff B' q c

/-- The local ring $C_q$ is a local ring of every localization `D` of `C` over which it lies. -/
private theorem isLocalization_atPrime_comap (S : Submonoid C) [IsLocalization S D]
    (hS : S ≤ q.primeCompl) :
    IsLocalization.AtPrime B' ((maximalIdeal B').comap (algebraMap D B')) := by
  let n : Ideal D := (maximalIdeal B').comap (algebraMap D B')
  have hn (c : C) : algebraMap C D c ∈ n ↔ c ∈ q := algebraMap_mem_comap_maximalIdeal_iff q c
  have := IsLocalization.isLocalization_of_submonoid_le D B' S q.primeCompl hS
  refine IsLocalization.isLocalization_of_is_exists_mul_mem B' (q.primeCompl.map
    (algebraMap C D)) n.primeCompl ?_ fun x ↦ ?_
  · rintro _ ⟨c, hc, rfl⟩ h
    exact hc ((hn c).1 h)
  · obtain ⟨⟨c, s⟩, hc⟩ := IsLocalization.surj S x.1
    refine ⟨algebraMap C D s, c, fun h ↦ ?_, (mul_comm _ _).trans hc |>.symm⟩
    have := (hn c).2 h
    rw [← hc] at this
    exact (n.primeCompl.mul_mem x.2 fun h ↦ hS s.2 ((hn _).1 h)) this

end Intermediate

section Hurwitz

variable {A B B' C K L : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [CommRing C]
  [Algebra B C] [Module.Finite B C] [Module.IsTorsionFree B C]
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero (ResidueField A)] [Algebra B A]
  [CommRing B'] [IsDomain B'] [IsDiscreteValuationRing B'] [Algebra C B'] [Algebra A B']
  [Algebra B B'] [IsScalarTower B C B'] [IsScalarTower B A B'] [FaithfulSMul A B']
  [IsLocalHom (algebraMap A B')]
  [Field K] [Algebra B K] [IsFractionRing B K] [CommRing L] [Algebra K L] [Algebra C L]
  [Algebra B L] [IsScalarTower B K L] [IsScalarTower B C L]
  [IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors B)) L]

omit [Algebra B B'] [IsScalarTower B C B'] [IsScalarTower B A B'] in
/-- `exists_forall_trace_eq_and_addVal_add_one_eq` with the localization `D` of `C` at the elements
of `B` outside `p` given. -/
private theorem exists_forall_trace_eq_and_addVal_add_one_eq_of_localization (p : Ideal B)
    [p.IsPrime] [IsLocalization.AtPrime A p] (q : Ideal C) [q.IsPrime] [IsLocalization.AtPrime B' q]
    {D : Type*} [CommRing D] [Algebra C D]
    [IsLocalization (Algebra.algebraMapSubmonoid C p.primeCompl) D] [Algebra A D] [Algebra B D]
    [IsScalarTower B C D] [IsScalarTower B A D] [Algebra D B'] [IsScalarTower C D B']
    [IsScalarTower A D B'] (hSq : Algebra.algebraMapSubmonoid C p.primeCompl ≤ q.primeCompl)
    {l : C →ₗ[B] B} (hl : ∀ f : C →ₗ[B] B, ∃ v ∉ q, ∃ b, ∀ x, f (v * x) = l (b * x)) :
    ∃ u ∉ q, ∃ e : C, (∀ x : C, Algebra.trace K L (algebraMap C L (u * x)) =
        algebraMap B K (l (e * x))) ∧
      addVal B' (algebraMap C B' e) + 1 = ramificationIdx A B' := by
  have : Module.FinitePresentation B C := Module.finitePresentation_of_finite B C
  let M := p.primeCompl
  let n : Ideal D := (maximalIdeal B').comap (algebraMap D B')
  have : IsLocalization.AtPrime B' n := isLocalization_atPrime_comap q _ hSq
  have : Module.Finite A D := .of_isLocalization B C M
  have hM : M ≤ nonZeroDivisors B := p.primeCompl_le_nonZeroDivisors
  have : Module.IsTorsionFree A D :=
    IsLocalizedModule.isTorsionFree (IsScalarTower.toAlgHom B C D).toLinearMap M
  have : Module.Free A D := Module.free_of_finite_type_torsion_free'
  obtain ⟨l', hl'⟩ := exists_linearMap_apply_algebraMap (A := A) (D := D) M l
  have key := exists_forall_eq_of_forall_exists (A := A) (D := D) M hSq hl hl'
  obtain ⟨u, hu, e, he⟩ := key (Algebra.trace A D)
  refine ⟨u, hu, e, fun x ↦ ?_, ?_⟩
  · let : Algebra A K := IsLocalization.localizationAlgebraOfSubmonoidLe A K M _ hM
    have : IsScalarTower B A K :=
      IsLocalization.localization_isScalarTower_of_submonoid_le A K _ _ hM
    rw [trace_algebraMap_eq (A := A) (D := D) M hM, map_mul, he, ← map_mul, hl',
      ← IsScalarTower.algebraMap_apply]
  · rw [IsScalarTower.algebraMap_apply C D B']
    exact addVal_add_one_eq_ramificationIdx_of_trace n (fun f ↦ by
      obtain ⟨v, hv, b, h⟩ := key f
      exact ⟨_, fun h ↦ hv ((algebraMap_mem_comap_maximalIdeal_iff q v).1 h), _, h⟩)
        (fun h ↦ hu ((algebraMap_mem_comap_maximalIdeal_iff q u).1 h)) he

/-- Let `C` be a finite torsion-free algebra over the Noetherian domain `B`, and let $B' = C_q$ and
$A = B_p$ be discrete valuation rings, `q` over `p`, with residue field of `A` of characteristic
zero.  Let the linear form `l` generate the linear forms on `C` near `q`.  Near `q` the trace of
$C \otimes_B K$ over $K = \operatorname{Frac}(B)$ is the multiple of `l` by an element `e` of
valuation $r - 1$, for the ramification index `r` of $B'$ over `A`. -/
theorem exists_forall_trace_eq_and_addVal_add_one_eq (p : Ideal B) [p.IsPrime]
    [IsLocalization.AtPrime A p] (q : Ideal C) [q.IsPrime] [IsLocalization.AtPrime B' q]
    {l : C →ₗ[B] B}
    (hl : ∀ f : C →ₗ[B] B, ∃ v ∉ q, ∃ b, ∀ x, f (v * x) = l (b * x)) :
    ∃ u ∉ q, ∃ e : C, (∀ x : C, Algebra.trace K L (algebraMap C L (u * x)) =
        algebraMap B K (l (e * x))) ∧
      addVal B' (algebraMap C B' e) + 1 = ramificationIdx A B' := by
  let M := p.primeCompl
  let S := Algebra.algebraMapSubmonoid C M
  let D := Localization S
  let : Algebra A D := localizationAlgebra M C
  have : IsScalarTower B A D := .of_algebraMap_eq' (IsLocalization.map_comp _).symm
  have hSq : S ≤ q.primeCompl := by
    rintro _ ⟨s, hs, rfl⟩ hq
    have h1 := (IsLocalization.map_units A (⟨s, hs⟩ : M)).map (algebraMap A B')
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B C B'] at h1
    exact (IsLocalization.AtPrime.isUnit_to_map_iff B' q _).1 h1 hq
  let : Algebra D B' := (IsLocalization.lift (M := S) (S := D) (g := algebraMap C B')
    fun s ↦ IsLocalization.map_units B' (⟨s, hSq s.2⟩ : q.primeCompl)).toAlgebra
  have : IsScalarTower C D B' := .of_algebraMap_eq fun c ↦ (IsLocalization.lift_eq _ c).symm
  have : IsScalarTower B D B' := .of_algebraMap_eq fun b ↦ by
    rw [IsScalarTower.algebraMap_apply B C D, ← IsScalarTower.algebraMap_apply C D B',
      ← IsScalarTower.algebraMap_apply B C B']
  have : IsScalarTower A D B' := .of_algebraMap_eq' (IsLocalization.ringHom_ext M
    (RingHom.ext fun b ↦ by simp [← IsScalarTower.algebraMap_apply]))
  exact exists_forall_trace_eq_and_addVal_add_one_eq_of_localization (A := A) (D := D) p q hSq hl

end Hurwitz
