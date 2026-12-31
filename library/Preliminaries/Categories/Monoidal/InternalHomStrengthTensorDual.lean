/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/InternalHomStrengthTensorDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InternalHomStrength
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# The strength of an internal hom at a dualizable factor

For an adjunction `- ⊗ M ⊣ H` in a monoidal category, the strength `K ⊗ H(L) ⟶ H(K ⊗ L)` is natural
in `K`, and is invertible if `K` has a right dual ([Stacks, Tag 0ATN]). -/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The strength is natural in the tensor factor. -/
theorem internalHomStrength_naturality_left {M : C} {H : C ⥤ C} (a : tensorRight M ⊣ H)
    {K K' : C} (φ : K ⟶ K') (L : C) :
    φ ▷ H.obj L ≫ internalHomStrength a K' L = internalHomStrength a K L ≫ H.map (φ ▷ L) := by
  apply (a.homEquiv _ _).symm.injective
  rw [a.homEquiv_naturality_left_symm, a.homEquiv_naturality_right_symm]
  simp only [internalHomStrength, Equiv.symm_apply_apply]
  change (φ ▷ H.obj L) ▷ M ≫ (α_ K' (H.obj L) M).hom ≫ K' ◁ a.counit.app L =
    ((α_ K (H.obj L) M).hom ≫ K ◁ a.counit.app L) ≫ φ ▷ L
  simp only [associator_naturality_left_assoc, ← whisker_exchange, Category.assoc,
    Functor.id_obj]

end CategoryTheory.MonoidalCategory

end
