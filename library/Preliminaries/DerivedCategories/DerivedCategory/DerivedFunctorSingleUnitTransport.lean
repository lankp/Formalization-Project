/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedFunctorSingleUnitTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleAcyclic

/-!
# The unit at objects in degree zero along an equality of functors

Let `w' = w` be additive functors `A ⥤ B` and `α` the unit of a right derived functor of `w'`.  This
file compares the maps `w(X)[0] ⟶ Rw(X[0])` and `w'(X)[0] ⟶ Rw(X[0])` of
`DCAG.DerivedFunctor.singleUnit`.

## Main results

* `DCAG.DerivedFunctor.singleUnit_eqToHom_comp` and
  `DCAG.DerivedFunctor.singleUnit_eq_comp_eqToHom`: they differ by the identification
`w(X)[0] = w'(X)[0]`.  -/

@[expose] public noncomputable section

open CategoryTheory DerivedCategory

namespace DCAG.DerivedFunctor

universe wA vA uA wB vB uB

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

/-- For `w' = w`, the map `singleUnit` of `w` at `eqToHom _ ≫ α` is `w(X)[0] = w'(X)[0]` followed by
the map `singleUnit` of `w'` at `α`. -/
theorem singleUnit_eqToHom_comp (w w' : A ⥤ B) [hw₁ : w.Additive] [hw₂ : w'.Additive]
    (hw : w' = w) (Rw : DerivedCategory A ⥤ DerivedCategory B)
    (h : w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh =
      w'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh)
    (α : w'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh ⟶ Qh ⋙ Rw) :
    singleUnit w Rw (eqToHom h ≫ α) =
      (Functor.isoWhiskerRight (eqToIso hw) (DerivedCategory.singleFunctor B 0)).inv ≫
        singleUnit w' Rw α := by
  subst hw
  simp

/-- For `w' = w`, the map `singleUnit` of `w'` at `α` is `w'(X)[0] = w(X)[0]` followed by the map
`singleUnit` of `w` at `eqToHom _ ≫ α`. -/
theorem singleUnit_eq_comp_eqToHom (w w' : A ⥤ B) [hw₁ : w.Additive] [hw₂ : w'.Additive]
    (hw : w' = w) (Rw : DerivedCategory A ⥤ DerivedCategory B)
    (h : w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh =
      w'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh)
    (α : w'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh ⟶ Qh ⋙ Rw) :
    singleUnit w' Rw α =
      (Functor.isoWhiskerRight (eqToIso hw) (DerivedCategory.singleFunctor B 0)).hom ≫
        singleUnit w Rw (eqToHom h ≫ α) := by
  subst hw
  simp

end DCAG.DerivedFunctor
