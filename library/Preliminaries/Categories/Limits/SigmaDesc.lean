/-
Added to AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316, by Pat Lank:
StacksFrontier/CategoryTheory/Limits/SigmaDesc.lean
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Functors that send all but one summand of a coproduct to zero

## Main results

* `CategoryTheory.Limits.isIso_map_sigmaDesc_of_isZero`

## Tags

coproduct, preservation of colimits
-/

public section

namespace CategoryTheory.Limits

/-- Let `F` preserve a coproduct, and let `F` send every summand but the `i`-th to zero.  A morphism
`f` from the coproduct is sent to an isomorphism if its component at `i` is. -/
theorem isIso_map_sigmaDesc_of_isZero {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {J : Type*} (X : J → C) [HasCoproduct X]
    [PreservesColimit (Discrete.functor X) F] (i : J) (h : ∀ j, j ≠ i → IsZero (F.obj (X j)))
    {Y : C} (f : ∀ j, X j ⟶ Y) (hf : IsIso (F.map (f i))) : IsIso (F.map (Sigma.desc f)) := by
  have hi : F.map (Sigma.ι X i) ≫ F.map (Sigma.desc f) = F.map (f i) := by
    rw [← F.map_comp, Sigma.ι_comp_desc]
  have : Epi (F.map (Sigma.ι X i)) := ⟨fun g g' hg ↦
    (isColimitOfPreserves F (coproductIsCoproduct X)).hom_ext fun ⟨j⟩ ↦ by
      by_cases hj : j = i
      · subst hj
        exact hg
      · exact (h j hj).eq_of_src _ _⟩
  have : IsSplitMono (F.map (Sigma.ι X i)) := .mk' ⟨F.map (Sigma.desc f) ≫ inv (F.map (f i)), by
    rw [reassoc_of% hi, IsIso.hom_inv_id]⟩
  have := isIso_of_epi_of_isSplitMono (F.map (Sigma.ι X i))
  exact IsIso.of_isIso_fac_left hi

end CategoryTheory.Limits
