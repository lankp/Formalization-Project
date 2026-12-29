/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Limits/BiproductMatrixFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# An additive functor carries a matrix of morphisms to the matrix of its values

Let `F : C ⥤ D` be an additive functor between preadditive categories with finite biproducts.
`F` carries a finite biproduct to a finite biproduct, by
`CategoryTheory.Functor.mapBiproduct`, and the content of this file is that the comparison
isomorphism turns the morphism of biproducts given by a matrix `m` into the morphism given by the
matrix of the values of `F`:

`(F.mapBiproduct f).inv ≫ F(matrix m) ≫ (F.mapBiproduct g).hom = matrix (fun j k ↦ F(m j k))`.

Two companion computations are recorded with it: a biproduct whose summands `F` annihilates is
annihilated by `F`, and composing a matrix with a diagonal morphism multiplies the matrix by the
diagonal entries on the corresponding side. Together they are what it takes to read a complex of
biproducts — a Koszul complex, say — through an additive functor as the complex of biproducts of
the images, with the matrix of the differential unchanged.

## Main results

* `CategoryTheory.Functor.isZero_obj_biproduct`: **an additive functor annihilating every summand
  annihilates the biproduct.**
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
/-- **An additive functor which annihilates every summand of a finite biproduct annihilates the
biproduct.** -/
theorem isZero_obj_biproduct {J : Type} [Finite J] (f : J → C)
    (h : ∀ j, IsZero (F.obj (f j))) : IsZero (F.obj (⨁ f)) := by
  refine IsZero.of_iso ?_ (F.mapBiproduct f)
  rw [IsZero.iff_id_eq_zero]
  refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun k => ?_
  exact (h j).eq_of_src _ _

end Functor

end CategoryTheory

end
