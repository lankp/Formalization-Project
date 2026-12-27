/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Sections
import FourierMukai.ForStacks.AlgebraicGeometry.SpecStalk

/-!
# Rational functions on the spectrum of a domain

## Main definitions

* `AlgebraicGeometry.specGenericFunctionsEquiv`: the elements of the fraction field of `B` as
  rational functions on $\operatorname{Spec}(B)$.

## Main results

* `AlgebraicGeometry.exists_algebraMap_eq_iff_forall_orderAt_nonneg`: for a normal Noetherian domain
  `B`, an element of the fraction field lies in `B` if and only if its orders at the prime divisors
  are nonnegative.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 9.5 (1).
-/

public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable (B : CommRingCat.{u}) [IsDomain B] (K : Type u) [Field K] [Algebra B K]
  [IsFractionRing B K]

/-- The elements of the fraction field `K` of `B` are the rational functions on
$\operatorname{Spec}(B)$. -/
@[expose] noncomputable def specGenericFunctionsEquiv : K ≃+* (Spec B).GenericFunctions :=
  (IsLocalization.algEquiv (nonZeroDivisors B) K (Spec B).functionField).toRingEquiv.trans
    (Spec B).genericFunctionsEquiv.symm

variable {B K}

/-- The rational function given by an element of `B` is its germ at each generic point. -/
theorem specGenericFunctionsEquiv_algebraMap (b : B) (η : genericPoints (Spec B)) :
    specGenericFunctionsEquiv B K (algebraMap B K b) η =
      (Spec B).presheaf.germ ⊤ η.1 (Opens.mem_top _) ((Scheme.ΓSpecIso B).inv b) := by
  obtain rfl : η = ⟨genericPoint (Spec B), Scheme.genericPoint_mem_genericPoints _⟩ :=
    Subtype.ext (Set.mem_singleton_iff.1 (genericPoints_eq_singleton (α := Spec B) ▸ η.2))
  have h : (Spec B).genericFunctionsEquiv (specGenericFunctionsEquiv B K (algebraMap B K b)) =
      algebraMap B (Spec B).functionField b :=
    ((Spec B).genericFunctionsEquiv.apply_symm_apply _).trans (AlgEquiv.commutes _ b)
  exact h

variable [IsNormal (Spec B)] [IsLocallyNoetherian (Spec B)]

omit [IsLocallyNoetherian (Spec B)] in
theorem specGenericFunctionsEquiv_apply_ne_zero {k : K} (hk : k ≠ 0) (η : genericPoints (Spec B)) :
    specGenericFunctionsEquiv B K k η ≠ 0 :=
  Scheme.isUnit_iff_forall_ne_zero.1 ((IsUnit.mk0 k hk).map (specGenericFunctionsEquiv B K)) η

/-- An element of the fraction field `K` lies in the normal Noetherian domain `B` if and only if its
orders at the prime divisors of $\operatorname{Spec}(B)$ are nonnegative
([Lan26m, Remark 9.5 (1)]). -/
theorem exists_algebraMap_eq_iff_forall_orderAt_nonneg (k : K) :
    (∃ b : B, algebraMap B K b = k) ↔ ∀ y : Spec B, coheight y = 1 →
      0 ≤ (Spec B).orderAt (specGenericFunctionsEquiv B K k) y := by
  have h := Scheme.exists_section_iff_forall_orderAt_nonneg ⊤ (specGenericFunctionsEquiv B K k)
  simp only [Opens.mem_top, forall_const] at h
  refine Iff.trans ⟨?_, ?_⟩ h
  · rintro ⟨b, rfl⟩
    exact ⟨_, fun η _ ↦ (specGenericFunctionsEquiv_algebraMap b η).symm⟩
  · rintro ⟨s, hs⟩
    refine ⟨(Scheme.ΓSpecIso B).hom s, (specGenericFunctionsEquiv B K).injective ?_⟩
    ext η
    rw [specGenericFunctionsEquiv_algebraMap, Iso.hom_inv_id_apply]
    exact hs η trivial

/-- The order of a power is the multiple of the order. -/
theorem orderAt_specGenericFunctionsEquiv_zpow {k : K} (hk : k ≠ 0) (n : ℤ) (y : Spec B) :
    (Spec B).orderAt (specGenericFunctionsEquiv B K (k ^ n)) y =
      n * (Spec B).orderAt (specGenericFunctionsEquiv B K k) y := by
  let o : Kˣ →* Multiplicative ℤ := MonoidHom.mk'
    (fun v ↦ .ofAdd ((Spec B).orderAt (specGenericFunctionsEquiv B K v) y)) fun v v' ↦ by
      rw [Units.val_mul, map_mul, Scheme.orderAt_mul
        (specGenericFunctionsEquiv_apply_ne_zero v.ne_zero _)
        (specGenericFunctionsEquiv_apply_ne_zero v'.ne_zero _), ofAdd_add]
  have h := congrArg Multiplicative.toAdd (map_zpow o (Units.mk0 k hk) n)
  rw [toAdd_zpow, smul_eq_mul] at h
  exact (by rw [Units.val_zpow_eq_zpow_val, Units.val_mk0] :
    ((Units.mk0 k hk ^ n : Kˣ) : K) = k ^ n) ▸ h

end AlgebraicGeometry
