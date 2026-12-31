/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Limits/BiproductMatrixFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# An additive functor that annihilates the summands of a biproduct
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe v v' u u'

namespace CategoryTheory

namespace Functor

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
  (F : C ⥤ D) [F.Additive]

omit [HasFiniteBiproducts D] in
/-- An additive functor which annihilates every summand of a finite biproduct annihilates the
biproduct. -/
theorem isZero_obj_biproduct {J : Type} [Finite J] (f : J → C)
    (h : ∀ j, IsZero (F.obj (f j))) : IsZero (F.obj (⨁ f)) := by
  refine IsZero.of_iso ?_ (F.mapBiproduct f)
  rw [IsZero.iff_id_eq_zero]
  refine biproduct.hom_ext' _ _ fun j ↦ biproduct.hom_ext _ _ fun k ↦ ?_
  exact (h j).eq_of_src _ _

end Functor

end CategoryTheory

end
