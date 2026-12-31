/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartHomRestrSliceBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom

/-!
# The components of the restriction of a morphism to a smaller slice

## Main results

* `homRestr_app_apply`: the components of `homRestr`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 03EM
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.PresheafOfModules

universe v₁ u₁ t₁

variable {C : Type u₁} [Category.{v₁} C] (O : Cᵒᵖ ⥤ CommRingCat)
  (M N : _root_.PresheafOfModules.{t₁} (ringPresheaf O))

/-- The component of a relocalization, on a section.  Over an object `Z` of the slice at the smaller
index the relocalization of `α` along `f` is `α` over `Over.mk (Z.hom ≫ f)`, the image of `Z` in the
slice at the larger index. -/
theorem homRestr_app_apply {V U : C} (f : V ⟶ U)
    (α : (restrFun O U).obj M ⟶ (restrFun O U).obj N) (Z : (Over V)ᵒᵖ)
    (x : ((restrFun O V).obj M).obj Z) :
    ((homRestr O M N f α).app Z).hom x =
      ((α.app (op (Over.mk (Z.unop.hom ≫ f)))).hom x) := rfl

end DCAG.PresheafOfModules

end
