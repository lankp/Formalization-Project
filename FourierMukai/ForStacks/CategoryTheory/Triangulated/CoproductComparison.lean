/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.CategoryTheory.Triangulated.CoproductComparison

/-!
# Coproducts under functors that invert the same comparison maps

A composite `F ⋙ H` preserves coproducts if `H` does and inverts the coproduct comparison maps of
`F` (AxiomMath's `CategoryTheory.Limits.sigmaComparison_comp`).  This file passes from one such
functor `H` to another which inverts the morphisms that `H` inverts.

## Main results

* `CategoryTheory.Limits.preservesColimitsOfShape_comp_of_isIso_map_imp`

## Tags

coproduct, comparison map, preserves colimits
-/

public section

namespace CategoryTheory.Limits

universe w

variable {A C D E E' : Type*} [Category* A] [Category* C] [Category* D] [Category* E] [Category* E']

/-- Let `G : A ⥤ C` and `U : C ⥤ D` be functors, and let `U` preserve coproducts.  If `H` inverts
every morphism which `H'` inverts, `U ⋙ H'` and `(G ⋙ U) ⋙ H'` preserve coproducts, and so does
`H`, then `(G ⋙ U) ⋙ H` preserves coproducts. -/
theorem preservesColimitsOfShape_comp_of_isIso_map_imp {J : Type w} [HasCoproductsOfShape J A]
    [HasCoproductsOfShape J C] [HasCoproductsOfShape J D] [HasCoproductsOfShape J E]
    [HasCoproductsOfShape J E'] (G : A ⥤ C) (U : C ⥤ D) (H : D ⥤ E) (H' : D ⥤ E')
    [PreservesColimitsOfShape (Discrete J) U] [PreservesColimitsOfShape (Discrete J) H]
    [PreservesColimitsOfShape (Discrete J) (U ⋙ H')]
    [PreservesColimitsOfShape (Discrete J) ((G ⋙ U) ⋙ H')]
    (h : ∀ {K L : D} (f : K ⟶ L), IsIso (H'.map f) → IsIso (H.map f)) :
    PreservesColimitsOfShape (Discrete J) ((G ⋙ U) ⋙ H) := by
  refine preservesColimitsOfShape_discrete_of_isIso_sigmaComparison _ fun X ↦ ?_
  have hX : IsIso (sigmaComparison H' fun j ↦ U.obj (G.obj (X j))) := by
    have h₁ : IsIso (sigmaComparison (U ⋙ H') fun j ↦ G.obj (X j)) := inferInstance
    rw [sigmaComparison_comp] at h₁
    exact IsIso.of_isIso_comp_right _ (H'.map (sigmaComparison U fun j ↦ G.obj (X j)))
  have := h _ (isIso_map_sigmaComparison_of_isIso_comp (G ⋙ U) H' X inferInstance hX)
  rw [sigmaComparison_comp]
  infer_instance

end CategoryTheory.Limits
