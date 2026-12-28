/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.GenericPoints
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.MaximallyDominating
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Sections
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Units

/-!
# The pullback of rational functions: composition, open immersions and local rings

## Main results

* `AlgebraicGeometry.Scheme.Hom.genericPullback_comp`: $(h \circ g)^*f = g^*(h^*f)$.
* `AlgebraicGeometry.Scheme.Hom.exists_genericPullback_eq`: a rational function on an open subscheme
  is the restriction of a rational function on the scheme.
* `AlgebraicGeometry.Scheme.Hom.genericPullback_apply_eq_stalkSpecializes`: the pullback of a
  function which comes from the local ring at $h(y)$.
* `AlgebraicGeometry.Scheme.one_le_orderAt_genericPullback`: its order at `y` is positive if the
  function vanishes at $h(y)$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (3).
* [Kol13] J. Kollár, *Singularities of the minimal model program*, 2.10.
-/

public section

open CategoryTheory IsLocalRing Order

universe u

namespace AlgebraicGeometry

open Scheme

variable {W Y Z : Scheme.{u}}

/-- $(h \circ g)^*f = g^*(h^*f)$ for rational functions. -/
theorem Scheme.Hom.genericPullback_comp (g : Z ⟶ Y) (h : Y ⟶ W)
    (hg : IsMaximallyDominating g) (hh : IsMaximallyDominating h)
    (hgh : IsMaximallyDominating (g ≫ h))
    (f : W.GenericFunctions) :
    (g ≫ h).genericPullback hgh f = g.genericPullback hg (h.genericPullback hh f) := by
  funext ζ
  simp only [Scheme.Hom.genericPullback_apply]
  exact ConcreteCategory.congr_hom (Scheme.Hom.stalkMap_comp g h ζ.1) _

theorem Scheme.Hom.genericPullback_congr {g h : Y ⟶ W} (e : g = h)
    (hg : IsMaximallyDominating g) (hh : IsMaximallyDominating h) (f : W.GenericFunctions) :
    g.genericPullback hg f = h.genericPullback hh f := by
  subst e
  rfl

/-- A rational function on an open subscheme which is nonzero on every component is the restriction
of such a function on the whole scheme. -/
theorem Scheme.Hom.exists_genericPullback_eq (j : Y ⟶ W) [IsOpenImmersion j]
    {f : Y.GenericFunctions} (hf : ∀ η, f η ≠ 0) [IsNormal W] :
    ∃ g : W.GenericFunctions, (∀ η, g η ≠ 0) ∧
      j.genericPullback (isMaximallyDominating_of_flat j) g = f := by
  classical
  have key (η : genericPoints W) : ∃ v : W.presheaf.stalk η.1, v ≠ 0 ∧
      ∀ (ζ : genericPoints Y) (e : j ζ.1 = η.1), j.stalkMap ζ.1 (e ▸ v) = f ζ := by
    by_cases h : ∃ ζ : genericPoints Y, j ζ.1 = η.1
    · obtain ⟨ζ, hζ⟩ := h
      obtain ⟨η, hη⟩ := η
      dsimp only at hζ
      subst hζ
      refine ⟨inv (j.stalkMap ζ.1) (f ζ), fun h0 ↦ hf ζ ?_, fun ζ' e ↦ ?_⟩
      · exact (ConcreteCategory.congr_hom (IsIso.inv_hom_id (j.stalkMap ζ.1)) (f ζ)).symm.trans
          ((congrArg (j.stalkMap ζ.1) h0).trans (map_zero _))
      · obtain rfl : ζ' = ζ := Subtype.ext (j.isOpenEmbedding.injective e)
        exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (j.stalkMap ζ'.1)) (f ζ')
    · let := (isField_stalk_of_mem_genericPoints η.2).toField
      exact ⟨1, one_ne_zero, fun ζ e ↦ (h ⟨ζ, e⟩).elim⟩
  choose g hg hg' using key
  exact ⟨g, hg, funext fun ζ ↦ hg' ⟨_, _⟩ ζ rfl⟩

/-- If a rational function comes from the element `x` of the local ring at $h(y)$, then its pullback
comes from the image of `x` in the local ring at `y`. -/
theorem Scheme.Hom.genericPullback_apply_eq_stalkSpecializes (h : Y ⟶ W)
    (hh : IsMaximallyDominating h) [IsNormal W]
    [IsLocallyNoetherian W] {y : Y} {ψ : W.GenericFunctions} {x : W.presheaf.stalk (h y)}
    (hψ : ψ (W.componentGenericPoint (h y)) = W.presheaf.stalkSpecializes
      (W.componentGenericPoint_specializes (h y)) x) :
    h.genericPullback hh ψ (Y.componentGenericPoint y) =
      Y.presheaf.stalkSpecializes (Y.componentGenericPoint_specializes y) (h.stalkMap y x) := by
  have s := Y.componentGenericPoint_specializes y
  have key (η : genericPoints W) (hη : (η : W) ⤳ h y) : ψ η = W.presheaf.stalkSpecializes hη x := by
    obtain rfl := Scheme.eq_componentGenericPoint hη
    exact hψ
  refine (h.genericPullback_apply hh ψ _).trans ?_
  rw [key ⟨_, hh.mapsTo (Y.componentGenericPoint y).2⟩ (s.map h.continuous)]
  exact h.stalkSpecializes_stalkMap_apply _ y s x

/-- **The order of a function which vanishes at `h y`.**  If a rational function comes from the
maximal ideal of the local ring at $h(y)$, then its pullback has positive order at a point `y` of
codimension one. -/
theorem Scheme.one_le_orderAt_genericPullback [IsNormal W] [IsLocallyNoetherian W] [IsNormal Y]
    [IsLocallyNoetherian Y] (h : Y ⟶ W)
    (hh : IsMaximallyDominating h) {y : Y} (hy : coheight y = 1)
    (ψ : W.GenericFunctionsˣ) {x : W.presheaf.stalk (h y)} (hx : x ∈ maximalIdeal _)
    (hψ : (ψ : W.GenericFunctions) (W.componentGenericPoint (h y)) =
      W.presheaf.stalkSpecializes (W.componentGenericPoint_specializes (h y)) x) :
    1 ≤ Y.orderAt (h.genericPullback hh ψ) y := by
  have s := Y.componentGenericPoint_specializes y
  let φ : Y.GenericFunctionsˣ := Units.map (h.genericPullback hh).toMonoidHom ψ
  have e : (φ : Y.GenericFunctions) (Y.componentGenericPoint y) =
      Y.presheaf.stalkSpecializes s (h.stalkMap y x) :=
    h.genericPullback_apply_eq_stalkSpecializes hh hψ
  have h0 : 0 ≤ Y.orderAt φ y :=
    (orderAt_nonneg_iff hy s (isUnit_iff_forall_ne_zero.1 φ.isUnit _)).2 ⟨_, e.symm⟩
  refine h0.lt_of_ne fun h1 ↦ ?_
  obtain ⟨a, ha, ha'⟩ := exists_isUnit_stalkSpecializes_eq s hy φ h1.symm
  obtain rfl := injective_stalkSpecializes_of_mem_genericPoints (Subtype.prop _) s (ha'.trans e)
  exact (mem_maximalIdeal _).1 hx (isUnit_of_map_unit (h.stalkMap y).hom x ha)

end AlgebraicGeometry
