/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedDegreeColimits
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor

/-!
# Doubling the degrees of a graded algebra of sheaves of modules

For a graded algebra $\mathcal{A}$ of sheaves of modules, the graded algebra with
$\mathcal{A}_m$ in degree $2m$ and zero in the odd degrees.  For the symmetric algebra of a sheaf
of modules $\mathcal{V}$ it is the symmetric algebra with $\mathcal{V}$ placed in degree two.

## Main definitions

* `SheafOfModules.GradedAlgebra.doubleDegrees`: the graded algebra with doubled degrees.
* `SheafOfModules.GradedAlgebra.doubleDegreesPieceIso`: its piece of degree $2m$ is
  $\mathcal{A}_m$.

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

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

universe t a v₁ u₁

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

namespace GradedAlgebra

variable (A : GradedAlgebra.{t, a} R)

/-- The product $\mathcal{A}_i \times \mathcal{A}_j \to \mathcal{A}_l$ of a graded algebra for
$i + j = l$. -/
def mulOfEq (i j l : ℤ) (h : i + j = l) : BilinearMap (A.piece i) (A.piece j) (A.piece l) :=
  h ▸ A.mul i j

theorem mulOfEq_heq (i j l : ℤ) (h : i + j = l) (W : Cᵒᵖ) (x : (A.piece i).val.obj W)
    (y : (A.piece j).val.obj W) :
    HEq ((A.mulOfEq i j l h).app W x y) ((A.mul i j).app W x y) := by
  subst h
  rfl

theorem mulOfEq_assoc (i j k m n l : ℤ) (h₁ : i + j = m) (h₂ : m + k = l) (h₃ : j + k = n)
    (h₄ : i + n = l) (W : Cᵒᵖ) (x : (A.piece i).val.obj W) (y : (A.piece j).val.obj W)
    (z : (A.piece k).val.obj W) :
    (A.mulOfEq m k l h₂).app W ((A.mulOfEq i j m h₁).app W x y) z =
      (A.mulOfEq i n l h₄).app W x ((A.mulOfEq j k n h₃).app W y z) := by
  subst h₁ h₃
  exact eq_of_heq ((A.mulOfEq_heq _ _ _ h₂ W _ _).trans
    ((A.mul_assoc i j k W x y z).trans (A.mulOfEq_heq _ _ _ h₄ W _ _).symm))

theorem one_mulOfEq (i : ℤ) (W : Cᵒᵖ) (x : (A.piece i).val.obj W) :
    (A.mulOfEq 0 i i (zero_add i)).app W (A.one.eval W) x = x :=
  eq_of_heq ((A.mulOfEq_heq _ _ _ _ W _ _).trans (A.one_mul i W x))

theorem mulOfEq_one (i : ℤ) (W : Cᵒᵖ) (x : (A.piece i).val.obj W) :
    (A.mulOfEq i 0 i (add_zero i)).app W x (A.one.eval W) = x :=
  eq_of_heq ((A.mulOfEq_heq _ _ _ _ W _ _).trans (A.mul_one i W x))

variable [HasZeroObject (SheafOfModules.{a} R)]

/-- The sheaf of modules $\mathcal{A}_{n/2}$ for $n$ even and zero for $n$ odd. -/
def doubledPiece (n : ℤ) : SheafOfModules.{a} R :=
  if Even n then A.piece (n / 2) else 0

/-- For $n$ even, `SheafOfModules.GradedAlgebra.doubledPiece` is $\mathcal{A}_m$, $2m = n$. -/
def doubledPieceIso (m n : ℤ) (h : 2 * m = n) : A.doubledPiece n ≅ A.piece m :=
  eqToIso ((ite_eq_left (h ▸ even_two_mul m)).trans (congrArg A.piece (by lia)))

theorem isZero_doubledPiece (n : ℤ) (hn : ¬ Even n) : IsZero (A.doubledPiece n) :=
  (isZero_zero _).of_iso (eqToIso (ite_eq_right hn))

theorem subsingleton_doubledPiece (n : ℤ) (hn : ¬ Even n) (W : Cᵒᵖ) :
    Subsingleton ((A.doubledPiece n).val.obj W) :=
  subsingleton_of_forall_eq 0 fun x ↦
    congrArg (fun f : A.doubledPiece n ⟶ A.doubledPiece n ↦ f.val.app W x)
      ((A.isZero_doubledPiece n hn).eq_of_src (𝟙 _) 0)

/-- The product of the pieces with doubled degrees: the product of $\mathcal{A}$ in even degrees
and zero otherwise. -/
def doubledMul (i j l : ℤ) (h : i + j = l) :
    BilinearMap (A.doubledPiece i) (A.doubledPiece j) (A.doubledPiece l) :=
  if hij : Even i ∧ Even j then
    (((A.mulOfEq (i / 2) (j / 2) (l / 2)
        (by obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := hij; lia)).compLeft
      (A.doubledPieceIso (i / 2) i (Int.two_mul_ediv_two_of_even hij.1)).hom.val).compRight
      (A.doubledPieceIso (j / 2) j (Int.two_mul_ediv_two_of_even hij.2)).hom.val).postcomp
      (A.doubledPieceIso (l / 2) l (Int.two_mul_ediv_two_of_even (h ▸ hij.1.add hij.2))).inv.val
  else zeroBilinear _ _ _

theorem doubledPieceIso_hom_inv_apply (m n : ℤ) (h : 2 * m = n) (W : Cᵒᵖ)
    (x : (A.doubledPiece n).val.obj W) :
    (A.doubledPieceIso m n h).inv.val.app W ((A.doubledPieceIso m n h).hom.val.app W x) = x :=
  congrArg (fun f : A.doubledPiece n ⟶ A.doubledPiece n ↦ f.val.app W x)
    (A.doubledPieceIso m n h).hom_inv_id

theorem doubledPieceIso_inv_hom_apply (m n : ℤ) (h : 2 * m = n) (W : Cᵒᵖ)
    (x : (A.piece m).val.obj W) :
    (A.doubledPieceIso m n h).hom.val.app W ((A.doubledPieceIso m n h).inv.val.app W x) = x :=
  congrArg (fun f : A.piece m ⟶ A.piece m ↦ f.val.app W x) (A.doubledPieceIso m n h).inv_hom_id

theorem doubledMul_app (i j l i' j' l' : ℤ) (h : i + j = l) (hi : 2 * i' = i) (hj : 2 * j' = j)
    (hl : 2 * l' = l) (W : Cᵒᵖ) (x : (A.doubledPiece i).val.obj W)
    (y : (A.doubledPiece j).val.obj W) :
    (A.doubledMul i j l h).app W x y =
      (A.doubledPieceIso l' l hl).inv.val.app W ((A.mulOfEq i' j' l' (by lia)).app W
        ((A.doubledPieceIso i' i hi).hom.val.app W x)
        ((A.doubledPieceIso j' j hj).hom.val.app W y)) := by
  obtain rfl : i' = i / 2 := by lia
  obtain rfl : j' = j / 2 := by lia
  obtain rfl : l' = l / 2 := by lia
  exact congrArg
    (fun f : BilinearMap (A.doubledPiece i) (A.doubledPiece j) (A.doubledPiece l) ↦ f.app W x y)
    (dite_eq_left ⟨hi ▸ even_two_mul _, hj ▸ even_two_mul _⟩)

theorem doubledMul_app_of_not_even (i j l : ℤ) (h : i + j = l) (hij : ¬ (Even i ∧ Even j))
    (W : Cᵒᵖ) (x : (A.doubledPiece i).val.obj W) (y : (A.doubledPiece j).val.obj W) :
    (A.doubledMul i j l h).app W x y = 0 := by
  rw [doubledMul, dite_eq_right hij, zeroBilinear_app]

theorem doubledMul_assoc (i j k m n l : ℤ) (h₁ : i + j = m) (h₂ : m + k = l) (h₃ : j + k = n)
    (h₄ : i + n = l) (W : Cᵒᵖ) (x : (A.doubledPiece i).val.obj W)
    (y : (A.doubledPiece j).val.obj W) (z : (A.doubledPiece k).val.obj W) :
    (A.doubledMul m k l h₂).app W ((A.doubledMul i j m h₁).app W x y) z =
      (A.doubledMul i n l h₄).app W x ((A.doubledMul j k n h₃).app W y z) := by
  by_cases h : Even i ∧ Even j ∧ Even k
  · obtain ⟨⟨i', hi⟩, ⟨j', hj⟩, ⟨k', hk⟩⟩ := h
    rw [A.doubledMul_app m k l (i' + j') k' (i' + j' + k') h₂ (by lia) (by lia) (by lia),
      A.doubledMul_app i j m i' j' (i' + j') h₁ (by lia) (by lia) (by lia),
      A.doubledMul_app i n l i' (j' + k') (i' + j' + k') h₄ (by lia) (by lia) (by lia),
      A.doubledMul_app j k n j' k' (j' + k') h₃ (by lia) (by lia) (by lia),
      doubledPieceIso_inv_hom_apply, doubledPieceIso_inv_hom_apply]
    exact congrArg _ (A.mulOfEq_assoc _ _ _ _ _ _ _ _ _ _ W _ _ _)
  · have hl : (A.doubledMul m k l h₂).app W ((A.doubledMul i j m h₁).app W x y) z = 0 := by
      by_cases hij : Even i ∧ Even j
      · exact A.doubledMul_app_of_not_even _ _ _ _ (fun h' ↦ h ⟨hij.1, hij.2, h'.2⟩) W _ _
      · rw [A.doubledMul_app_of_not_even _ _ _ _ hij, map_zero, AddMonoidHom.zero_apply]
    have hr : (A.doubledMul i n l h₄).app W x ((A.doubledMul j k n h₃).app W y z) = 0 := by
      by_cases hjk : Even j ∧ Even k
      · exact A.doubledMul_app_of_not_even _ _ _ _ (fun h' ↦ h ⟨h'.1, hjk⟩) W _ _
      · rw [A.doubledMul_app_of_not_even _ _ _ _ hjk, map_zero]
    rw [hl, hr]

/-- The unit of the graded algebra with doubled degrees. -/
def doubledOne : (A.doubledPiece 0).sections :=
  sectionsMap (A.doubledPieceIso 0 0 rfl).inv A.one

theorem doubledOne_eval (W : Cᵒᵖ) :
    A.doubledOne.eval W = (A.doubledPieceIso 0 0 rfl).inv.val.app W (A.one.eval W) :=
  rfl

theorem doubledOne_mul (i : ℤ) (W : Cᵒᵖ) (x : (A.doubledPiece i).val.obj W) :
    (A.doubledMul 0 i i (zero_add i)).app W (A.doubledOne.eval W) x = x := by
  by_cases hi : Even i
  · obtain ⟨i', hi'⟩ := hi
    rw [A.doubledMul_app 0 i i 0 i' i' _ rfl (by lia) (by lia), doubledOne_eval,
      doubledPieceIso_inv_hom_apply, one_mulOfEq, doubledPieceIso_hom_inv_apply]
  · exact (A.subsingleton_doubledPiece i hi W).elim _ _

theorem doubledMul_one (i : ℤ) (W : Cᵒᵖ) (x : (A.doubledPiece i).val.obj W) :
    (A.doubledMul i 0 i (add_zero i)).app W x (A.doubledOne.eval W) = x := by
  by_cases hi : Even i
  · obtain ⟨i', hi'⟩ := hi
    rw [A.doubledMul_app i 0 i i' 0 i' _ (by lia) rfl (by lia), doubledOne_eval,
      doubledPieceIso_inv_hom_apply, mulOfEq_one, doubledPieceIso_hom_inv_apply]
  · exact (A.subsingleton_doubledPiece i hi W).elim _ _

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
