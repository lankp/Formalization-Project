/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/ExtremalDegrees.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Single complexes and functors that commute with the shift

A functor between derived categories that commutes with the shift carries an object in degree `a` to
the shift by `-a` of its value on that object in degree zero.
-/

@[expose] public noncomputable section

open CategoryTheory DerivedCategory

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.ExtremalDegrees

universe u v w w'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type w} [Category.{w'} D] [Abelian D]

/-- The value of `F` on `N` in degree `a` is the shift by `-a` of its value on `N` in degree zero.
-/
def mapSingleShiftIso (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ] (N : C)
    (a : ℤ) :
    F.obj ((singleFunctor C a).obj N) ≅ (F.obj ((singleFunctor C 0).obj N))⟦-a⟧ :=
  F.mapIso (((singleFunctors C).shiftIso (-a) a 0 (by lia)).app N).symm ≪≫
    (F.commShiftIso (-a)).app ((singleFunctor C 0).obj N)

end DCAG.ExtremalDegrees
