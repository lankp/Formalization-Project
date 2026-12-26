/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.Category.ModuleCat.Sheaf.DoubleDegrees.Defs

/-!
# Doubling the degrees of a graded algebra of sheaves of modules

For a graded algebra $\mathcal{A}$ of sheaves of modules, the graded algebra with
$\mathcal{A}_m$ in degree $2m$ and zero in the odd degrees.  For the symmetric algebra of a sheaf
of modules $\mathcal{V}$ it is the symmetric algebra with $\mathcal{V}$ placed in degree two.  It is
`SheafOfModules.GradedAlgebra.doubleDegrees`, in `DoubleDegrees/Defs.lean`.

## Main results

* `SheafOfModules.GradedAlgebra.isZero_doubleDegrees_piece`: its pieces of odd degree are zero.
* `SheafOfModules.GradedAlgebra.doubleDegreesPieceIso_mul`,
  `SheafOfModules.GradedAlgebra.doubleDegreesPieceIso_one`: the identifications of the pieces of
  even degree are compatible with the products and the units.

## Implementation notes

The graded algebras are AxiomMath's `SheafOfModules.GradedAlgebra`, whose associativity and unit
laws are heterogeneous equalities; here the products are indexed by the degree $l$ of the target
together with an equality $i + j = l$.

## Tags

graded algebra, sheaf of modules, symmetric algebra
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

universe t a v₁ u₁

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

namespace GradedAlgebra

variable (A : GradedAlgebra.{t, a} R)

variable [HasZeroObject (SheafOfModules.{a} R)]

/-- The pieces of odd degree of the graded algebra with doubled degrees are zero. -/
theorem isZero_doubleDegrees_piece (n : ℤ) (hn : Odd n) : IsZero (A.doubleDegrees.piece n) :=
  A.isZero_doubledPiece n (Int.not_even_iff_odd.2 hn)

/-- The identifications of the pieces of even degree with those of $\mathcal{A}$ are compatible
with the products. -/
theorem doubleDegreesPieceIso_mul (i j : ℤ) (W : Cᵒᵖ)
    (x : (A.doubleDegrees.piece (2 * i)).val.obj W)
    (y : (A.doubleDegrees.piece (2 * j)).val.obj W) :
    (A.doubleDegreesPieceIso (i + j) _ (mul_add 2 i j)).hom.val.app W
        ((A.doubleDegrees.mul (2 * i) (2 * j)).app W x y) =
      (A.mul i j).app W ((A.doubleDegreesPieceIso i _ rfl).hom.val.app W x)
        ((A.doubleDegreesPieceIso j _ rfl).hom.val.app W y) :=
  (congrArg _ (A.doubledMul_app (2 * i) (2 * j) _ i j (i + j) rfl rfl rfl (mul_add 2 i j) W
    x y)).trans (A.doubledPieceIso_inv_hom_apply _ _ _ W _)

/-- The identifications of the pieces of even degree with those of $\mathcal{A}$, in the other
direction, are compatible with the products. -/
theorem doubleDegrees_mulOfEq_inv (i j l i' j' l' : ℤ) (h : i + j = l) (h' : i' + j' = l')
    (hi : 2 * i' = i) (hj : 2 * j' = j) (hl : 2 * l' = l) (U : Cᵒᵖ)
    (y : (A.piece i').val.obj U) (z : (A.piece j').val.obj U) :
    (A.doubleDegrees.mulOfEq i j l h).app U ((A.doubleDegreesPieceIso i' i hi).inv.val.app U y)
      ((A.doubleDegreesPieceIso j' j hj).inv.val.app U z) =
    (A.doubleDegreesPieceIso l' l hl).inv.val.app U ((A.mulOfEq i' j' l' h').app U y z) := by
  subst h
  refine (A.doubledMul_app i j (i + j) i' j' l' rfl hi hj hl U _ _).trans ?_
  exact congrArg _ (congrArg₂ (fun u v ↦ (A.mulOfEq i' j' l' h').app U u v)
    (A.doubledPieceIso_inv_hom_apply i' i hi U y) (A.doubledPieceIso_inv_hom_apply j' j hj U z))

/-- The identification of the piece of degree zero is compatible with the units. -/
theorem doubleDegreesPieceIso_one (W : Cᵒᵖ) :
    (A.doubleDegreesPieceIso 0 0 rfl).hom.val.app W (A.doubleDegrees.one.eval W) =
      A.one.eval W :=
  A.doubledPieceIso_inv_hom_apply 0 0 rfl W _

end GradedAlgebra

end SheafOfModules
