/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Localization.Integral
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.EvalOne

import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalProperties.Submodule

/-!
# Localization of a trace, and evaluation at `1`

Let `A → B` be a finitely presented finite homomorphism of rings, `T` a `B`-module, `N` an
`A`-module and `τ : T → N` an `A`-linear map such that every `A`-linear map `B → N` is
`b ↦ τ (b t)` for a unique `t` in `T`: thus `T = Hom_A(B, N)`, and `τ` is the evaluation at `1`.
Let `q` be a prime of `A` whose local ring is a field `K`, and suppose that `A → K` extends to `B`.
The localization of `τ` at `q` is a `K`-linear map `δ`.

## Main results

* `integralClosure.bijective_of_trace`: `δ` is an isomorphism.
* `integralClosure.mem_range_evalOne_iff_of_trace`: let `B` be the integral closure of `A` in `K`
  and `R = A_p` for a prime `p` containing `q`.  Then `δ` identifies the localization of `T` at `p`
  with the image of the evaluation at `1` on the homomorphisms from the integral closure of `R` in
  `K` to `N_p`.
* `integralClosure.mem_range_evalOne_of_forall_exists`: membership in that image is checked at the
  maximal ideals of the integral closure.
-/

@[expose] public section

namespace integralClosure

section

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.FinitePresentation A B]
  {T N N' : Type*} [AddCommGroup T] [Module A T] [Module B T]
  [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']

/-- A linear map from `B` to a localization of `N` is, up to a denominator, given by an element of
`T`. -/
private theorem exists_trace_eq_smul (S : Submonoid A) (l : N →ₗ[A] N') [IsLocalizedModule S l]
    {τ : T →ₗ[A] N} (hτ : ∀ h : B →ₗ[A] N, ∃! t : T, ∀ b : B, τ (b • t) = h b)
    (H : B →ₗ[A] N') : ∃ (t : T) (s : S), ∀ b : B, l (τ (b • t)) = (s : A) • H b := by
  obtain ⟨h, s, hs⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S l H
  obtain ⟨t, ht, -⟩ := hτ h
  exact ⟨t, s, fun b ↦ (congrArg l (ht b)).trans (LinearMap.congr_fun hs b)⟩

variable [IsScalarTower A B T]

/-- The linear map `b ↦ τ (b t)`. -/
private def functional (τ : T →ₗ[A] N) (t : T) : B →ₗ[A] N :=
  τ ∘ₗ (LinearMap.toSpanSingleton B T t).restrictScalars A

/-- An element of `T` is killed by a denominator if the linear map that it gives is zero in the
localization of `N`. -/
private theorem exists_smul_eq_zero (S : Submonoid A) (l : N →ₗ[A] N') [IsLocalizedModule S l]
    {τ : T →ₗ[A] N} (hτ : ∀ h : B →ₗ[A] N, ∃! t : T, ∀ b : B, τ (b • t) = h b) {t : T}
    (ht : ∀ b : B, l (τ (b • t)) = 0) : ∃ s : S, (s : A) • t = 0 := by
  obtain ⟨s, hs⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S l
    (functional (B := B) τ t) 0 (LinearMap.ext fun b ↦ (ht b).trans (map_zero l).symm)
  refine ⟨s, (hτ 0).unique (fun b ↦ ?_) fun b ↦ (congrArg τ (smul_zero b)).trans (map_zero τ)⟩
  rw [smul_comm, map_smul]
  exact (LinearMap.congr_fun hs b).trans (smul_zero _)

end

variable {A B K : Type*} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] [Module.FinitePresentation A B]
  {T N Ω W : Type*} [AddCommGroup T] [Module A T] [Module B T] [IsScalarTower A B T]
  [AddCommGroup N] [Module A N]
  [AddCommGroup Ω] [Module A Ω] [Module K Ω] [IsScalarTower A K Ω]
  [AddCommGroup W] [Module A W] [Module K W] [IsScalarTower A K W]

variable (q : Ideal A) [q.IsPrime] [IsLocalization.AtPrime K q]
  (j : T →ₗ[A] Ω) [IsLocalizedModule q.primeCompl j] (l : N →ₗ[A] W)
  [IsLocalizedModule q.primeCompl l]

omit [Algebra A B] [IsScalarTower A B K] [Module.FinitePresentation A B] [Module B T]
  [IsScalarTower A B T] [IsLocalizedModule q.primeCompl j] in
/-- An injective map from an `A`-module to a `K`-vector space is the localization at `q` if every
vector has a nonzero multiple, by an element of `B`, in the image. -/
theorem isLocalizedModule_of_exists_smul_eq (hinj : Function.Injective j)
    (h : ∀ x : Ω, ∃ b : B, algebraMap B K b ≠ 0 ∧ ∃ t, algebraMap B K b • x = j t) :
    IsLocalizedModule q.primeCompl j where
  map_units s := by
    refine (Module.End.isUnit_iff _).2 ?_
    have h : ⇑(algebraMap A (Module.End A Ω) s) =
        fun x ↦ (IsLocalization.map_units K s).unit • x :=
      funext fun x ↦ (algebraMap_smul K (s : A) x).symm
    exact h ▸ MulAction.bijective _
  surj x := by
    obtain ⟨b, hb, t, ht⟩ := h x
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj q.primeCompl (algebraMap B K b)⁻¹
    refine ⟨⟨a • t, s⟩, (algebraMap_smul K (s : A) x).symm.trans
      (Eq.trans ?_ (j.map_smul a t).symm)⟩
    rw [← ht, ← algebraMap_smul K a (algebraMap B K b • x), smul_smul]
    refine congrArg (· • x) (Eq.trans ?_ (congrArg (· * algebraMap B K b) hs))
    rw [mul_right_comm, inv_mul_cancel₀ hb, one_mul]
  exists_of_eq h := ⟨1, congrArg _ (hinj h)⟩

include q in
/-- The localization `δ` of a trace `τ : T → N` at a prime `q` whose local ring is a field `K` is
bijective, if `A → K` extends to `B`. -/
theorem bijective_of_trace {δ : Ω →ₗ[K] W}
    (hj : ∀ (b : B) (t : T), j (b • t) = algebraMap B K b • j t) {τ : T →ₗ[A] N}
    (hτ : ∀ h : B →ₗ[A] N, ∃! t : T, ∀ b : B, τ (b • t) = h b)
    (hδ : ∀ t, δ (j t) = l (τ t)) : Function.Bijective δ := by
  have hq (s : q.primeCompl) : algebraMap A K s ≠ 0 := (IsLocalization.map_units K s).ne_zero
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨t, s⟩, hs⟩ := IsLocalizedModule.surj q.primeCompl j x
    have hs' : algebraMap A K s • x = j t := (algebraMap_smul K (s : A) x).trans hs
    obtain ⟨s', hs''⟩ := exists_smul_eq_zero (B := B) q.primeCompl l hτ (t := t) fun b ↦ by
      rw [← hδ, hj, map_smul, ← hs', map_smul, hx, smul_zero,
        smul_zero]
    have h0 : algebraMap A K s' • j t = 0 := by
      rw [algebraMap_smul, ← map_smul, hs'', map_zero]
    rw [← hs'] at h0
    exact (smul_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left (hq s'))).resolve_left (hq s)
  · intro w
    let H : B →ₗ[A] W := (LinearMap.toSpanSingleton K W w).restrictScalars A ∘ₗ
      (IsScalarTower.toAlgHom A B K).toLinearMap
    obtain ⟨t, s, ht⟩ := exists_trace_eq_smul (T := T) q.primeCompl l hτ H
    refine ⟨(algebraMap A K s)⁻¹ • j t, ?_⟩
    have h1 := ht 1
    rw [one_smul, ← algebraMap_smul K (s : A)] at h1
    rw [map_smul, hδ, h1, smul_smul, inv_mul_cancel₀ (hq s), one_smul]
    exact (congrArg (· • w) (map_one (algebraMap B K))).trans (one_smul K w)

section

variable {R ω : Type*} [CommRing R] [Algebra A R] [Algebra R K] [IsScalarTower A R K]
  [AddCommGroup ω] [Module A ω] [Module R ω] [IsScalarTower A R ω] [Module R W]
  [IsScalarTower R K W] [IsIntegralClosure B A K]

omit [Module.FinitePresentation A B] in
variable (A B K R) in
/-- The map from the integral closure `B` of `A` in `K` to the integral closure of `R` in `K`. -/
private noncomputable def toIntegralClosure : B →ₗ[A] integralClosure R K where
  toFun b := ⟨algebraMap B K b, (IsIntegralClosure.isIntegral_iff.2 ⟨b, rfl⟩ :
    IsIntegral A (algebraMap B K b)).tower_top⟩
  map_add' b c := Subtype.ext (map_add _ b c)
  map_smul' a b := Subtype.ext ((IsScalarTower.toAlgHom A B K).toLinearMap.map_smul a b)

omit [Module.FinitePresentation A B] in
/-- The integral closure of `A_p` in `K` is the localization at `p` of the integral closure of
`A`. -/
private theorem isLocalizedModule_toIntegralClosure (p : Ideal A) [p.IsPrime]
    [IsLocalization.AtPrime R p] :
    IsLocalizedModule p.primeCompl (toIntegralClosure A B K R) where
  map_units s := by
    refine (Module.End.isUnit_iff _).2 ?_
    have h : ⇑(algebraMap A (Module.End A (integralClosure R K)) s) =
        fun c ↦ (IsLocalization.map_units R s).unit • c :=
      funext fun c ↦ (algebraMap_smul R (s : A) c).symm
    exact h ▸ MulAction.bijective _
  surj c := by
    obtain ⟨s, hs⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl _ c.2
    obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).1 hs
    exact ⟨⟨b, s⟩, Subtype.ext hb.symm⟩
  exists_of_eq h := ⟨1, congrArg _ (IsIntegralClosure.algebraMap_injective B A K
    (congrArg Subtype.val h))⟩

include q in
/-- Let `B` be the integral closure of `A` in `K`, `R = A_p` for a prime `p`, and `δ` the
localization of a trace `τ : T → N` at a prime `q` with local ring `K`.  Then `δ β` is the value at
`1` of a homomorphism from the integral closure of `R` in `K` to `N_p` if and only if `β` is in the
localization of `T` at `p`. -/
theorem mem_range_evalOne_iff_of_trace {δ : Ω →ₗ[K] W} (p : Ideal A) [p.IsPrime]
    [IsLocalization.AtPrime R p] (l' : N →ₗ[A] ω) [IsLocalizedModule p.primeCompl l']
    (m : ω →ₗ[R] W) (hm : ∀ n, m (l' n) = l n)
    (hj : ∀ (b : B) (t : T), j (b • t) = algebraMap B K b • j t)
    {τ : T →ₗ[A] N} (hτ : ∀ h : B →ₗ[A] N, ∃! t : T, ∀ b : B, τ (b • t) = h b)
    (hδ : ∀ t, δ (j t) = l (τ t)) (β : Ω) :
    δ β ∈ LinearMap.range (evalOne K m) ↔
      ∃ s ∈ p.primeCompl, ∃ t : T, algebraMap A K s • β = j t := by
  have h1 : toIntegralClosure A B K R 1 = 1 := Subtype.ext (map_one (algebraMap B K))
  constructor
  · rintro ⟨H, hH⟩
    obtain ⟨t, s, ht⟩ := exists_trace_eq_smul (T := T) p.primeCompl l' hτ
      (H.restrictScalars A ∘ₗ toIntegralClosure A B K R)
    refine ⟨s, s.2, t, (bijective_of_trace q j l hj hτ hδ).1 ?_⟩
    have h2 := ht 1
    rw [one_smul, ← algebraMap_smul R (s : A)] at h2
    rw [map_smul, hδ, ← hm, h2, map_smul, ← hH, evalOne_apply,
      IsScalarTower.algebraMap_apply A R K, algebraMap_smul]
    exact congrArg (fun c ↦ algebraMap A R s • m (H c)) h1.symm
  · rintro ⟨s, hs, t, hβ⟩
    have := isLocalizedModule_toIntegralClosure (B := B) (K := K) (R := R) p
    let u := (IsLocalization.map_units R (⟨s, hs⟩ : p.primeCompl)).unit
    have hu : (u : R) = algebraMap A R s := rfl
    let H : integralClosure R K →ₗ[R] ω := (IsLocalizedModule.map p.primeCompl
      (toIntegralClosure A B K R) l' (functional τ t)).extendScalarsOfIsLocalization p.primeCompl R
    have hH : H 1 = l' (τ t) := by
      rw [← h1]
      refine (IsLocalizedModule.map_apply p.primeCompl _ l' (functional τ t) (1 : B)).trans ?_
      exact congrArg (fun x ↦ l' (τ x)) (one_smul B t)
    refine ⟨(↑u⁻¹ : R) • H, ?_⟩
    rw [map_smul, evalOne_apply, hH, hm, ← hδ, ← hβ, map_smul,
      IsScalarTower.algebraMap_apply A R K, algebraMap_smul, ← hu, smul_smul, Units.inv_mul,
      one_smul]

/-- An element `w` of `W` is the value at `1` of a homomorphism from the integral closure of `R` to
`ω` if, for every maximal ideal of the integral closure, a multiple of `w` by an element outside it
is such a value ([Stacks, Tag 00HN]). -/
theorem mem_range_evalOne_of_forall_exists {q' : Ideal R} [q'.IsPrime]
    [IsLocalization.AtPrime K q'] [IsLocalRing R] (m : ω →ₗ[R] W) (w : W)
    (h : ∀ P : Ideal (integralClosure R K), P.IsMaximal →
      P.under R = IsLocalRing.maximalIdeal R →
      ∃ c ∉ P, (c : K) • w ∈ LinearMap.range (evalOne K m)) :
    w ∈ LinearMap.range (evalOne K m) := by
  let N : Submodule (integralClosure R K) W :=
    { toAddSubmonoid := (LinearMap.range (evalOne K m)).toAddSubmonoid
      smul_mem' := fun c _ hw ↦ smul_mem_range_evalOne q' m c hw }
  refine Submodule.mem_of_localization_maximal _
    (fun P _ ↦ LocalizedModule.mkLinearMap P.primeCompl W) w N fun P hP ↦ ?_
  have : Algebra.IsIntegral R (integralClosure R K) := inferInstance
  obtain ⟨c, hc, hcw⟩ := h P hP
    (IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under R P))
  exact (Submodule.mem_localized₀ ..).2
    ⟨_, hcw, ⟨c, hc⟩, IsLocalizedModule.mk'_eq_iff.2 (map_smul _ c w)⟩

end

end integralClosure
