/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.Category.ModuleCat.Sheaf.DoubleDegrees.DoubledPiece

/-!
# Doubling the degrees of a graded algebra of sheaves of modules: definitions

## Main definitions

* `SheafOfModules.GradedAlgebra.doubleDegrees`: the graded algebra with $\mathcal{A}_m$ in degree
  $2m$ and zero in the odd degrees.
* `SheafOfModules.GradedAlgebra.doubleDegreesPieceIso`: its piece of degree $2m$ is
  $\mathcal{A}_m$.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

universe t a v₁ u₁

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

namespace GradedAlgebra

variable (A : GradedAlgebra.{t, a} R)

variable [HasZeroObject (SheafOfModules.{a} R)]

/-- The graded algebra with $\mathcal{A}_m$ in degree $2m$ and zero in the odd degrees. -/
def doubleDegrees : GradedAlgebra.{t, a} R where
  piece := A.doubledPiece
  mul i j := A.doubledMul i j (i + j) rfl
  one := A.doubledOne
  mul_assoc i j k W x y z := by
    have key : ∀ l (h : i + (j + k) = l) (h' : i + j + k = l),
        HEq ((A.doubledMul (i + j) k (i + j + k) rfl).app W
            ((A.doubledMul i j (i + j) rfl).app W x y) z)
          ((A.doubledMul i (j + k) l h).app W x ((A.doubledMul j k (j + k) rfl).app W y z)) := by
      rintro _ h rfl
      exact heq_of_eq (A.doubledMul_assoc _ _ _ _ _ _ _ _ _ _ W x y z)
    exact key _ rfl (add_assoc i j k)
  one_mul i W x := by
    have key : ∀ l (h : 0 + i = l),
        HEq ((A.doubledMul 0 i l h).app W (A.doubledOne.eval W) x) x := by
      intro l h
      obtain rfl : i = l := (zero_add i).symm.trans h
      exact heq_of_eq (A.doubledOne_mul i W x)
    exact key _ rfl
  mul_one i W x := by
    have key : ∀ l (h : i + 0 = l),
        HEq ((A.doubledMul i 0 l h).app W x (A.doubledOne.eval W)) x := by
      intro l h
      obtain rfl : i = l := (add_zero i).symm.trans h
      exact heq_of_eq (A.doubledMul_one i W x)
    exact key _ rfl

/-- The piece of degree $n = 2m$ of the graded algebra with doubled degrees is
$\mathcal{A}_m$. -/
def doubleDegreesPieceIso (m n : ℤ) (h : 2 * m = n) : A.doubleDegrees.piece n ≅ A.piece m :=
  A.doubledPieceIso m n h

end GradedAlgebra

end SheafOfModules
