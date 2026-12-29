/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/InternalHomStrengthTensorDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InternalHomStrength
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# The strength of an internal-hom adjunction at a dualizable tensor factor

For an adjunction `- ⊗ M ⊣ H` in a monoidal category `C`, the strength
`CategoryTheory.MonoidalCategory.internalHomStrength`, `K ⊗ H(L) ⟶ H(K ⊗ L)`, is the diagonal
morphism of [Stacks, Tag 0BYS] in its adjunction-theoretic form. It is invertible when the source
`M` of the internal Hom is dualizable (`isIso_internalHomStrength_of_source_dual`). This file
proves the other half of [Stacks, Tag 0ATN] in the same form: the strength is invertible when the
tensor factor `K` has a right dual.

## The argument

If `K` and `K'` form an exact pairing, then morphisms `T ⟶ K ⊗ Z` are morphisms `K' ⊗ T ⟶ Z`
(`CategoryTheory.tensorLeftHomEquiv`). Composing with the strength is therefore, after these
identifications and the adjunction, the reassociation
`((K' ⊗ T) ⊗ M ⟶ L) ≃ (K' ⊗ (T ⊗ M) ⟶ L)`, a bijection; by Yoneda the strength is invertible.

## Main results

* `CategoryTheory.MonoidalCategory.internalHomStrength_naturality_left`: the strength is natural
  in the tensor factor.

## References

* [Stacks Project, Tag 0ATN](https://stacks.math.columbia.edu/tag/0ATN)
* [Stacks Project, Tag 0BYS](https://stacks.math.columbia.edu/tag/0BYS)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- **The strength is natural in the tensor factor.** -/
theorem internalHomStrength_naturality_left {M : C} {H : C ⥤ C} (a : tensorRight M ⊣ H)
    {K K' : C} (φ : K ⟶ K') (L : C) :
    φ ▷ H.obj L ≫ internalHomStrength a K' L = internalHomStrength a K L ≫ H.map (φ ▷ L) := by
  apply (a.homEquiv _ _).symm.injective
  rw [a.homEquiv_naturality_left_symm, a.homEquiv_naturality_right_symm]
  simp only [internalHomStrength, Equiv.symm_apply_apply]
  change (φ ▷ H.obj L) ▷ M ≫ (α_ K' (H.obj L) M).hom ≫ K' ◁ a.counit.app L =
    ((α_ K (H.obj L) M).hom ≫ K ◁ a.counit.app L) ≫ φ ▷ L
  rw [associator_naturality_left_assoc, ← whisker_exchange, Category.assoc]
  rfl

end CategoryTheory.MonoidalCategory

end
