/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Sections
import StacksFrontier.AlgebraicGeometry.GenericPointGluing.GenericPoints
import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr

/-!
# The order as a homomorphism, and orders of elements of local rings

On a normal locally Noetherian scheme the order at a point is a homomorphism from the group of the
rational functions which are nonzero on every component to the integers.  The order at a point of
codimension one of an element of its local ring is zero for a unit and one for a uniformizer, and
conversely a function of order zero comes from a unit.

## Main definitions

* `AlgebraicGeometry.Scheme.orderAtHom`: the order as a homomorphism of groups.

## Main results

* `AlgebraicGeometry.Scheme.exists_units_apply_eq`: a rational function with a given nonzero value
  at a generic point.
* `AlgebraicGeometry.Scheme.orderAt_eq_one_of_irreducible`: a uniformizer has order one.
* `AlgebraicGeometry.Scheme.exists_isUnit_stalkSpecializes_eq`: a function of order zero comes from
  a unit of the local ring.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 00PD.
-/

@[expose] public section

open CategoryTheory Order
open Stacks.AlgebraicGeometry.GenericPointGluing (eq_of_specializes_genericPoint)

universe u

namespace AlgebraicGeometry.Scheme

variable {W : Scheme.{u}} [IsNormal W]

/-- There is a rational function, nonzero on every component, with a given nonzero value at a
given generic point. -/
theorem exists_units_apply_eq (η : genericPoints W) {a : W.presheaf.stalk η.1} (ha : a ≠ 0) :
    ∃ ψ : W.GenericFunctionsˣ, (ψ : W.GenericFunctions) η = a := by
  classical
  let ψ : W.GenericFunctions := Function.update 1 η a
  have h : ψ η = a := Function.update_self (f := (1 : W.GenericFunctions)) η a
  have hψ : IsUnit ψ := by
    refine isUnit_iff_forall_ne_zero.2 fun ζ ↦ ?_
    by_cases hζ : ζ = η
    · rwa [hζ, h]
    · rw [show ψ ζ = _ from Function.update_of_ne hζ _ _]
      exact one_ne_zero
  exact ⟨hψ.unit, h⟩

variable [IsLocallyNoetherian W]

/-- The order at a point, as a homomorphism from the group of the rational functions which are
nonzero on every component. -/
noncomputable def orderAtHom (x : W) : W.GenericFunctionsˣ →* Multiplicative ℤ where
  toFun ψ := .ofAdd (W.orderAt ψ x)
  map_one' := congrArg _ (orderAt_one x)
  map_mul' f g := congrArg _ (orderAt_mul (isUnit_iff_forall_ne_zero.1 f.isUnit _)
    (isUnit_iff_forall_ne_zero.1 g.isUnit _))

theorem orderAtHom_apply (x : W) (ψ : W.GenericFunctionsˣ) :
    orderAtHom x ψ = .ofAdd (W.orderAt ψ x) := rfl

theorem orderAt_units_mul (ψ φ : W.GenericFunctionsˣ) (x : W) :
    W.orderAt ↑(ψ * φ) x = W.orderAt ψ x + W.orderAt φ x :=
  Multiplicative.ofAdd.injective (map_mul (orderAtHom x) ψ φ)

theorem orderAt_units_zpow (ψ : W.GenericFunctionsˣ) (n : ℤ) (x : W) :
    W.orderAt ↑(ψ ^ n) x = n * W.orderAt ψ x := by
  refine Multiplicative.ofAdd.injective ?_
  rw [← orderAtHom_apply, map_zpow, orderAtHom_apply, ← ofAdd_zsmul, smul_eq_mul]

omit [IsNormal W] [IsLocallyNoetherian W] in
/-- The values of a rational function are compatible with the specialization of generic points,
which is trivial. -/
theorem stalkSpecializes_apply_eq (f : W.GenericFunctions) {η ξ : genericPoints W}
    (h : (η : W) ⤳ ξ) : W.presheaf.stalkSpecializes h (f ξ) = f η := by
  obtain rfl : ξ = η := Subtype.ext (eq_of_specializes_genericPoint ξ.2 h).symm
  simp

variable {f : W.GenericFunctions} {x : W} {η : genericPoints W} (h : (η : W) ⤳ x)
  {a : W.presheaf.stalk x}

include h

/-- A rational function which comes from a unit of the local ring at `x` has order zero. -/
theorem orderAt_eq_zero_of_isUnit_of_specializes (ha : IsUnit a)
    (h' : W.presheaf.stalkSpecializes h a = f η) : W.orderAt f x = 0 := by
  obtain rfl := eq_componentGenericPoint h
  exact orderAt_eq_zero_of_isUnit ha h'

/-- A rational function which comes from a uniformizer of the local ring at a point of codimension
one has order one. -/
theorem orderAt_eq_one_of_irreducible (hx : coheight x = 1) (ha : Irreducible a)
    (h' : W.presheaf.stalkSpecializes h a = f η) : W.orderAt f x = 1 := by
  let : Algebra (W.presheaf.stalk x) (W.presheaf.stalk η.1) :=
    (W.presheaf.stalkSpecializes h).hom.toAlgebra
  have := isFractionRing_stalk_of_mem_genericPoints η.2 h
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hx
  have : Ring.KrullDimLE 1 (W.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  let : Field (W.presheaf.stalk η.1) := IsFractionRing.toField (W.presheaf.stalk x)
  have e : genericOrdHom η.2 h hx (W.presheaf.stalkSpecializes h a) = WithZero.exp 1 :=
    Ring.ordFrac_irreducible ha
  rw [orderAt_eq f hx η h, ← h', e]
  rfl

omit a in
/-- A rational function of order zero at a point of codimension one comes from a unit of the local
ring. -/
theorem exists_isUnit_stalkSpecializes_eq (hx : coheight x = 1) (ψ : W.GenericFunctionsˣ)
    (h₀ : W.orderAt ψ x = 0) : ∃ a : W.presheaf.stalk x, IsUnit a ∧
      W.presheaf.stalkSpecializes h a = (ψ : W.GenericFunctions) η := by
  have h₁ : W.orderAt ↑ψ⁻¹ x = 0 := by rw [orderAt_units_inv, h₀, neg_zero]
  obtain ⟨a, ha⟩ := (orderAt_nonneg_iff hx h (isUnit_iff_forall_ne_zero.1 ψ.isUnit η)).1 h₀.ge
  obtain ⟨b, hb⟩ := (orderAt_nonneg_iff hx h (isUnit_iff_forall_ne_zero.1 ψ⁻¹.isUnit η)).1 h₁.ge
  refine ⟨a, .of_mul_eq_one b (injective_stalkSpecializes_of_mem_genericPoints η.2 h ?_), ha⟩
  rw [map_mul, ha, hb, map_one, ← Pi.mul_apply, ψ.mul_inv, Pi.one_apply]

omit a in
/-- At a point of codimension one there is a uniformizer of the local ring which is a rational
function, nonzero on every component. -/
theorem exists_units_irreducible_stalkSpecializes_eq (hx : coheight x = 1) :
    ∃ (θ : W.GenericFunctionsˣ) (a : W.presheaf.stalk x), Irreducible a ∧
      W.presheaf.stalkSpecializes h a = (θ : W.GenericFunctions) η := by
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hx
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (W.presheaf.stalk x)
  obtain ⟨θ, hθ⟩ := exists_units_apply_eq η (a := W.presheaf.stalkSpecializes h ϖ)
    ((map_ne_zero_iff _ (injective_stalkSpecializes_of_mem_genericPoints η.2 h)).2 hϖ.ne_zero)
  exact ⟨θ, ϖ, hϖ, hθ.symm⟩

end AlgebraicGeometry.Scheme
