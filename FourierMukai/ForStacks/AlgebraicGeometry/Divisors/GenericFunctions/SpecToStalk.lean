/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.AlgebraicGeometry.SpecToStalk
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.MaximallyDominating
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Units

/-!
# Elements of a ring as rational functions on schemes over it

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.specToGeneric`: an element of `A` as a rational function on a scheme
  over $\operatorname{Spec} A$.

## Main results

* `AlgebraicGeometry.Scheme.Hom.genericPullback_specToGeneric`: compatibility with pullback.
* `AlgebraicGeometry.Scheme.Hom.orderAt_specToGeneric`: its order at a point of codimension one is
  the valuation in the local ring.

## Tags

rational function, discrete valuation ring, order
-/

@[expose] public section

open CategoryTheory TopologicalSpace IsLocalRing Order IsDiscreteValuationRing

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {A : CommRingCat.{u}} {Y Y' : Scheme.{u}}

/-- For $h \colon Y \to \operatorname{Spec} A$, an element of `A` as a rational function on `Y`. -/
noncomputable def specToGeneric (h : Y ⟶ Spec A) (a : A) : Y.GenericFunctions :=
  fun η ↦ h.specToStalk η.1 a

theorem genericPullback_specToGeneric (g : Y' ⟶ Y) (h : Y ⟶ Spec A)
    (hg : IsMaximallyDominating g) (a : A) :
    g.genericPullback hg (h.specToGeneric a) = (g ≫ h).specToGeneric a :=
  funext fun η ↦ (ConcreteCategory.congr_hom (specToStalk_comp g h η.1) a).symm

variable [IsNormal Y] [IsLocallyNoetherian Y]

/-- The order at a point of codimension one of the rational function defined by an element `a` of
`A`, not zero in the local ring, is the valuation of `a` in this ring. -/
theorem orderAt_specToGeneric (h : Y ⟶ Spec A) (a : A) {y : Y} (hy : coheight y = 1)
    [IsDiscreteValuationRing (Y.presheaf.stalk y)] {m : ℕ}
    (hm : addVal _ (h.specToStalk y a) = m) : Y.orderAt (h.specToGeneric a) y = m := by
  let η := Y.componentGenericPoint y
  have hs : (η : Y) ⤳ y := Y.componentGenericPoint_specializes y
  let := (Y.presheaf.stalkSpecializes hs).hom.toAlgebra
  have := isFractionRing_stalk_of_mem_genericPoints η.2 hs
  have ha : h.specToStalk y a ≠ 0 := fun h0 ↦ by simp [h0] at hm
  have h₁ : h.specToGeneric a η = algebraMap (Y.presheaf.stalk y) _ (h.specToStalk y a) :=
    (ConcreteCategory.congr_hom (h.specToStalk_stalkSpecializes hs) a).symm
  have : Ring.KrullDimLE 1 (Y.presheaf.stalk y) := krullDimLE_of_coheight_le hy.le
  let : Field (Y.presheaf.stalk η.1) := IsFractionRing.toField (Y.presheaf.stalk y)
  have h₂ : genericOrdHom η.2 hs hy (h.specToGeneric a η) = WithZero.exp (m : ℤ) := by
    rw [h₁]
    refine (Ring.ordFrac_eq_ord _ ha).trans ?_
    exact Ring.ordMonoidWithZeroHom_eq_coe _ (mem_nonZeroDivisors_of_ne_zero ha)
      ((Ring.ord_eq_addVal _).trans hm)
  rw [orderAt_eq _ hy η hs, h₂]
  rfl

end AlgebraicGeometry.Scheme.Hom
