/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/HomComplexAndStrictPerfection/TensorTotalComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact

/-!
# The tensor product of presheaves of modules on a ringed space

Presheaves of modules over the structure sheaf of a ringed space form a monoidal category whose
tensor product is additive in both variables.  The monoidal structure is that of Mathlib, stated for
`DCAG.structureSheaf`, which instance search does not unfold. -/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite

universe u

namespace DCAG.SheafOfModules

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

/-- The sections of the structure sheaf over an open set form a commutative ring. -/
noncomputable instance instCommRingStructureSheafObj (U : (Opens X)ᵒᵖ) :
    CommRing ((structureSheaf Rc).obj.obj U) :=
  inferInstanceAs (CommRing (Rc.obj.obj U))

/-- Presheaves of modules over the structure sheaf form a monoidal category. -/
noncomputable instance instMonoidalCategoryPresheafOfModules :
    MonoidalCategory (PresheafOfModules.{u} (structureSheaf Rc).obj) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := Rc.obj)

/-- The tensor product of presheaves of modules is additive in its first variable. -/
instance curriedTensor_additive :
    (curriedTensor (PresheafOfModules.{u} (structureSheaf Rc).obj)).Additive where
  map_add := by
    intro A B f g
    apply NatTrans.ext
    funext C
    ext U : 1
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    exact TensorProduct.add_tmul _ _ _

/-- The tensor product of presheaves of modules is additive in its second variable. -/
instance curriedTensor_obj_additive (A : PresheafOfModules.{u} (structureSheaf Rc).obj) :
    ((curriedTensor (PresheafOfModules.{u} (structureSheaf Rc).obj)).obj A).Additive where
  map_add := by
    intro B C f g
    ext U : 1
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    exact TensorProduct.tmul_add _ _ _

end DCAG.SheafOfModules

end
