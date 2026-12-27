/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.GenericPoints
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Basic

/-!
# The pullback of rational functions: composition and open immersions

## Main results

* `AlgebraicGeometry.Scheme.Hom.genericPullback_comp`: $(h \circ g)^*f = g^*(h^*f)$.
* `AlgebraicGeometry.Scheme.Hom.exists_genericPullback_eq`: a rational function on an open subscheme
  is the restriction of a rational function on the scheme.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (3).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

open Scheme

variable {W Y Z : Scheme.{u}}

/-- $(h \circ g)^*f = g^*(h^*f)$ for rational functions. -/
theorem Scheme.Hom.genericPullback_comp (g : Z ⟶ Y) (h : Y ⟶ W)
    (hg : Set.MapsTo g (genericPoints Z) (genericPoints Y))
    (hh : Set.MapsTo h (genericPoints Y) (genericPoints W))
    (hgh : Set.MapsTo (g ≫ h) (genericPoints Z) (genericPoints W))
    (f : W.GenericFunctions) :
    (g ≫ h).genericPullback hgh f = g.genericPullback hg (h.genericPullback hh f) := by
  funext ζ
  simp only [Scheme.Hom.genericPullback_apply]
  exact ConcreteCategory.congr_hom (Scheme.Hom.stalkMap_comp g h ζ.1) _

theorem Scheme.Hom.genericPullback_congr {g h : Y ⟶ W} (e : g = h)
    (hg : Set.MapsTo g (genericPoints Y) (genericPoints W))
    (hh : Set.MapsTo h (genericPoints Y) (genericPoints W)) (f : W.GenericFunctions) :
    g.genericPullback hg f = h.genericPullback hh f := by
  subst e
  rfl

/-- A rational function on an open subscheme which is nonzero on every component is the restriction
of such a function on the whole scheme. -/
theorem Scheme.Hom.exists_genericPullback_eq (j : Y ⟶ W) [IsOpenImmersion j]
    {f : Y.GenericFunctions} (hf : ∀ η, f η ≠ 0) [IsNormal W] :
    ∃ g : W.GenericFunctions, (∀ η, g η ≠ 0) ∧
      j.genericPullback j.mapsTo_genericPoints_of_isOpenImmersion g = f := by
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

end AlgebraicGeometry
