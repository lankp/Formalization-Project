/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.Tactic.Ring

/-!
# Monoid algebras along an injective homomorphism of monoids

## Main definitions

* `AddMonoidAlgebra.comapDomainHom`: the additive map `R[N'] → R[N]` that keeps the coefficients at
  the image of an injective homomorphism `f : N → N'`.

## Main results

* `AddMonoidAlgebra.isLocalization_mapDomain`: `R[N']` is a localization of `R[N]` if the elements
  of `N'` are differences of elements of `N`.
* `AddMonoidAlgebra.comapDomainHom_mapDomain_mul`: `R[N]` is a direct summand of `R[N']` if the
  complement of the image of `N` is stable under `N`.

## Tags

monoid algebra, localization, retraction
-/

@[expose] public section

namespace AddMonoidAlgebra

variable {R N N' : Type*} [CommRing R] [AddCommMonoid N] [AddCommMonoid N']

/-- Let `f : N → N'` be an injective homomorphism of commutative monoids and `T` a submonoid of `N`
whose image consists of invertible elements, such that every element of `N'` is a difference
`f a - f t` with `t ∈ T`.  Then `R[N']` is the localization of `R[N]` at the elements `t ∈ T`. -/
theorem isLocalization_mapDomain (f : N →+ N') (hf : Function.Injective f) (T : AddSubmonoid N)
    (hT : ∀ t ∈ T, IsAddUnit (f t)) (hsurj : ∀ x, ∃ a, ∃ t ∈ T, x + f t = f a) :
    letI := (mapDomainRingHom R f).toAlgebra
    IsLocalization ((AddSubmonoid.toSubmonoid T).map (of R N)) R[N'] := by
  let := (mapDomainRingHom R f).toAlgebra
  have hmap (x : R[N]) : algebraMap R[N] R[N'] x = mapDomain f x := rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, t, ht, rfl⟩
    obtain ⟨u, hu⟩ := hT t.toAdd ht
    refine IsUnit.of_mul_eq_one (single (↑(-u) : N') (1 : R)) ?_
    simp [hmap, single_mul_single, ← hu, one_def]
  · intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨(0, 1), by simp⟩
    | add x y hx hy =>
      obtain ⟨⟨a, s⟩, ha⟩ := hx
      obtain ⟨⟨b, t⟩, hb⟩ := hy
      refine ⟨(a * t + b * s, s * t), ?_⟩
      simp only [Submonoid.coe_mul, map_mul, map_add] at ha hb ⊢
      rw [← ha, ← hb]; ring
    | single u r =>
      obtain ⟨a, t, ht, h⟩ := hsurj u
      refine ⟨(single a r, ⟨of R N (.ofAdd t), _, ht, rfl⟩), ?_⟩
      simp [hmap, single_mul_single, h]
  · intro x y h
    exact ⟨1, by rw [mapDomain_injective hf h]⟩

/-- For an injective homomorphism `f : N → N'` the additive map `R[N'] → R[N]` which keeps the
coefficients at the image of `f`. -/
noncomputable def comapDomainHom (f : N →+ N') (hf : Function.Injective f) : R[N'] →+ R[N] where
  toFun x := .ofCoeff (x.coeff.comapDomain f hf.injOn)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- `comapDomainHom` is a left inverse of `mapDomain` for an injective homomorphism. -/
@[simp]
theorem comapDomainHom_mapDomain (f : N →+ N') (hf : Function.Injective f) (a : R[N]) :
    comapDomainHom f hf (mapDomain f a) = a := by
  ext n
  simp [comapDomainHom, mapDomain, Finsupp.mapDomain_apply_of_injective hf]

/-- If the complement of the image of `f` is stable under the image of `f`, then
`comapDomainHom` is linear over `R[N]`, so `R[N]` is a direct summand of `R[N']`. -/
theorem comapDomainHom_mapDomain_mul (f : N →+ N') (hf : Function.Injective f)
    (h : ∀ x y, f x + y ∈ Set.range f → y ∈ Set.range f) (a : R[N]) (b : R[N']) :
    comapDomainHom f hf (mapDomain f a * b) = a * comapDomainHom f hf b := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, mapDomain_add, hx, hy]
  | single u r =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | single v s =>
      by_cases hv : v ∈ Set.range f
      · obtain ⟨v, rfl⟩ := hv
        ext n
        simp [comapDomainHom, single_mul_single, ← map_add]
      · have h2 : comapDomainHom f hf (single v s) = 0 := by
          ext n
          simp only [comapDomainHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_single,
            Finsupp.comapDomain_apply, coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
          exact Finsupp.single_eq_of_ne fun h ↦ hv ⟨n, h⟩
        rw [h2, mul_zero]
        ext n
        simp only [mapDomain_single, single_mul_single, comapDomainHom, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk, coeff_single, Finsupp.comapDomain_apply, coeff_zero, Finsupp.coe_zero,
          Pi.zero_apply]
        exact Finsupp.single_eq_of_ne fun h' ↦ hv (h u v ⟨n, h'⟩)

end AddMonoidAlgebra
