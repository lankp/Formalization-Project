/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorIdeal.Defs
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorIdeal.Basic

/-!
# The ideal of an integral divisor

## Main results

* `AlgebraicGeometry.divisorIdeal_neg_single`: the ideal of an integral closed subscheme `E` of
  codimension one is the ideal of the divisor $-E$.
-/

public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}}

/-- A function on an affine open subset is in the ideal of an integral closed subscheme `E` if and
only if it vanishes at the generic point of `E`, or this point is not in the subset. -/
theorem Scheme.IdealSheafData.mem_ideal_iff_germ_mem_maximalIdeal (I : W.IdealSheafData)
    [IsIntegral I.subscheme] (U : W.affineOpens) (t : Γ(W, U)) :
    t ∈ I.ideal U ↔ ∀ h : I.subschemeι (genericPoint I.subscheme) ∈ U.1,
      W.presheaf.germ U.1 _ h t ∈ IsLocalRing.maximalIdeal
        (W.presheaf.stalk (I.subschemeι (genericPoint I.subscheme))) := by
  have hker : t ∈ I.ideal U ↔ I.subschemeι.app U t = 0 := by
    conv_lhs => rw [← I.ker_subschemeι, Scheme.Hom.ker_apply]
    exact RingHom.mem_ker
  have hgerm (h : I.subschemeι (genericPoint I.subscheme) ∈ U.1) :
      I.subscheme.presheaf.germ (I.subschemeι ⁻¹ᵁ U.1) (genericPoint I.subscheme) h
        (I.subschemeι.app U t) = 0 ↔ W.presheaf.germ U.1 _ h t ∈ IsLocalRing.maximalIdeal
          (W.presheaf.stalk (I.subschemeι (genericPoint I.subscheme))) := by
    let : Field (I.subscheme.presheaf.stalk (genericPoint I.subscheme)) :=
      inferInstanceAs (Field I.subscheme.functionField)
    rw [← Scheme.Hom.germ_stalkMap_apply, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      ← isUnit_map_iff (I.subschemeι.stalkMap (genericPoint I.subscheme)).hom, isUnit_iff_ne_zero,
      not_not]
  rw [hker]
  refine ⟨fun h0 h ↦ (hgerm h).1 (by rw [h0, map_zero]), fun h ↦ ?_⟩
  obtain hE | hE := isEmpty_or_nonempty (I.subschemeι ⁻¹ᵁ U.1)
  · have : Subsingleton Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.1) := by
      rw [show I.subschemeι ⁻¹ᵁ U.1 = ⊥ from Opens.ext (Set.isEmpty_coe_sort.1 hE)]
      infer_instance
    exact Subsingleton.elim _ _
  · have hη : genericPoint I.subscheme ∈ I.subschemeι ⁻¹ᵁ U.1 :=
      ((genericPoint_spec I.subscheme).mem_open_set_iff (I.subschemeι ⁻¹ᵁ U.1).isOpen).2
        (by simpa using Set.nonempty_coe_sort.1 hE)
    exact germ_injective_of_isIntegral I.subscheme _ hη (((hgerm hη).2 (h hη)).trans
      (map_zero _).symm)

open scoped Classical in
/-- The ideal of an integral closed subscheme `E` of codimension one is the ideal of the divisor
`-E`. -/
theorem divisorIdeal_neg_single (I : W.IdealSheafData) [IsIntegral I.subscheme]
    (h1 : coheight (I.subschemeι (genericPoint I.subscheme)) = 1) :
    divisorIdeal (-Function.locallyFinsuppWithin.single
      (I.subschemeι (genericPoint I.subscheme)) 1) = I := by
  refine Scheme.IdealSheafData.ext (funext fun U ↦ Ideal.ext fun t ↦ ?_)
  rw [mem_ideal_divisorIdeal_iff, I.mem_ideal_iff_germ_mem_maximalIdeal]
  refine ⟨fun h hU ↦ by simpa using h _ hU h1, fun h x hx _ ↦ ?_⟩
  obtain rfl | hne := eq_or_ne x (I.subschemeι (genericPoint I.subscheme))
  · simpa using h hx
  · simp [hne]

end AlgebraicGeometry
