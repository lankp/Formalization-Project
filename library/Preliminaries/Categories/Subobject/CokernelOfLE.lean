/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Subobject/CokernelOfLE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Quotients of equal subobjects
-/

@[expose] public section

universe v u

namespace CategoryTheory.Subobject

open Limits

/-- The isomorphism `N / W ≅ N' / W'` for subobjects `W = W'` and `N = N'` of an object. -/
noncomputable def cokernelOfLEIsoOfEq {A : Type u} [Category.{v} A] [HasZeroMorphisms A]
    [HasCokernels A] {Y : A}
    {W N W' N' : Subobject Y} (h : W ≤ N) (h' : W' ≤ N') (hW : W = W') (hN : N = N') :
    cokernel (Subobject.ofLE W N h) ≅ cokernel (Subobject.ofLE W' N' h') where
  hom := cokernel.desc _ (Subobject.ofLE N N' hN.le ≫ cokernel.π _) (by
    rw [Subobject.ofLE_comp_ofLE_assoc, ← Subobject.ofLE_comp_ofLE _ W' _ hW.le h',
      Category.assoc, cokernel.condition, comp_zero])
  inv := cokernel.desc _ (Subobject.ofLE N' N hN.ge ≫ cokernel.π _) (by
    rw [Subobject.ofLE_comp_ofLE_assoc, ← Subobject.ofLE_comp_ofLE _ W _ hW.ge h,
      Category.assoc, cokernel.condition, comp_zero])
  hom_inv_id := by
    refine coequalizer.hom_ext ?_
    simp
  inv_hom_id := by
    refine coequalizer.hom_ext ?_
    simp

end CategoryTheory.Subobject

end
