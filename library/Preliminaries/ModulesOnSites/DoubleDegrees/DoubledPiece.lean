/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor

/-!
# The pieces, the products and the unit of a graded algebra with doubled degrees

For a graded algebra $\mathcal{A}$ of sheaves of modules, the sheaves of modules with
$\mathcal{A}_m$ in degree $2m$ and zero in the odd degrees, with their products and their unit.  The
graded algebra they form is `SheafOfModules.GradedAlgebra.doubleDegrees`
(`DoubleDegrees/Defs.lean`).

## Main definitions

* `SheafOfModules.GradedAlgebra.mulOfEq`: the product $\mathcal{A}_i \times \mathcal{A}_j \to
  \mathcal{A}_l$ for $i + j = l$.
* `SheafOfModules.GradedAlgebra.doubledPiece`, `SheafOfModules.GradedAlgebra.doubledMul`,
  `SheafOfModules.GradedAlgebra.doubledOne`: the pieces, the products and the unit.

## Main results

* `SheafOfModules.GradedAlgebra.doubledMul_assoc`, `SheafOfModules.GradedAlgebra.doubledOne_mul`,
  `SheafOfModules.GradedAlgebra.doubledMul_one`: the products are associative and unital.
-/

@[expose] public section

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

/-- The product $\mathcal{A}_i \times \mathcal{A}_j \to \mathcal{A}_l$ for `i + j = l` has the same
values as the product with target $\mathcal{A}_{i+j}$, as a heterogeneous equality. -/
theorem mulOfEq_heq (i j l : ℤ) (h : i + j = l) (W : Cᵒᵖ) (x : (A.piece i).val.obj W)
    (y : (A.piece j).val.obj W) :
    HEq ((A.mulOfEq i j l h).app W x y) ((A.mul i j).app W x y) := by
  subst h
  rfl

/-- The products $\mathcal{A}_i \times \mathcal{A}_j \to \mathcal{A}_l$, `i + j = l`, of a graded
algebra are associative. -/
theorem mulOfEq_assoc (i j k m n l : ℤ) (h₁ : i + j = m) (h₂ : m + k = l) (h₃ : j + k = n)
    (h₄ : i + n = l) (W : Cᵒᵖ) (x : (A.piece i).val.obj W) (y : (A.piece j).val.obj W)
    (z : (A.piece k).val.obj W) :
    (A.mulOfEq m k l h₂).app W ((A.mulOfEq i j m h₁).app W x y) z =
      (A.mulOfEq i n l h₄).app W x ((A.mulOfEq j k n h₃).app W y z) := by
  subst h₁ h₃
  exact eq_of_heq ((A.mulOfEq_heq _ _ _ h₂ W _ _).trans
    ((A.mul_assoc i j k W x y z).trans (A.mulOfEq_heq _ _ _ h₄ W _ _).symm))

/-- The unit of a graded algebra is a left unit for the product
$\mathcal{A}_0 \times \mathcal{A}_i \to \mathcal{A}_i$. -/
theorem one_mulOfEq (i : ℤ) (W : Cᵒᵖ) (x : (A.piece i).val.obj W) :
    (A.mulOfEq 0 i i (zero_add i)).app W (A.one.eval W) x = x :=
  eq_of_heq ((A.mulOfEq_heq _ _ _ _ W _ _).trans (A.one_mul i W x))

/-- The unit of a graded algebra is a right unit for the product
$\mathcal{A}_i \times \mathcal{A}_0 \to \mathcal{A}_i$. -/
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

/-- The piece of odd degree `n` for the doubled degrees is zero. -/
theorem isZero_doubledPiece (n : ℤ) (hn : ¬ Even n) : IsZero (A.doubledPiece n) :=
  (isZero_zero _).of_iso (eqToIso (ite_eq_right hn))

/-- The piece of odd degree `n` for the doubled degrees has at most one section over every object
`W`. -/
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

/-- For `2m = n`, a section of the piece of degree `n` for the doubled degrees is unchanged by the
isomorphism to $\mathcal{A}_m$ followed by its inverse. -/
theorem doubledPieceIso_hom_inv_apply (m n : ℤ) (h : 2 * m = n) (W : Cᵒᵖ)
    (x : (A.doubledPiece n).val.obj W) :
    (A.doubledPieceIso m n h).inv.val.app W ((A.doubledPieceIso m n h).hom.val.app W x) = x :=
  congrArg (fun f : A.doubledPiece n ⟶ A.doubledPiece n ↦ f.val.app W x)
    (A.doubledPieceIso m n h).hom_inv_id

/-- For `2m = n`, a section of $\mathcal{A}_m$ is unchanged by the isomorphism to the piece of
degree `n` for the doubled degrees followed by the isomorphism back. -/
theorem doubledPieceIso_inv_hom_apply (m n : ℤ) (h : 2 * m = n) (W : Cᵒᵖ)
    (x : (A.piece m).val.obj W) :
    (A.doubledPieceIso m n h).hom.val.app W ((A.doubledPieceIso m n h).inv.val.app W x) = x :=
  congrArg (fun f : A.piece m ⟶ A.piece m ↦ f.val.app W x) (A.doubledPieceIso m n h).inv_hom_id

/-- In even degrees `i = 2i'` and `j = 2j'`, the product for the doubled degrees is the product
$\mathcal{A}_{i'} \times \mathcal{A}_{j'} \to \mathcal{A}_{l'}$, `2l' = i + j`, under the
identifications of the pieces. -/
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

/-- The product for the doubled degrees is zero unless both degrees are even. -/
theorem doubledMul_app_of_not_even (i j l : ℤ) (h : i + j = l) (hij : ¬ (Even i ∧ Even j))
    (W : Cᵒᵖ) (x : (A.doubledPiece i).val.obj W) (y : (A.doubledPiece j).val.obj W) :
    (A.doubledMul i j l h).app W x y = 0 := by
  rw [doubledMul, dite_eq_right hij, zeroBilinear_app]

/-- The product for the doubled degrees is associative. -/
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

/-- The unit for the doubled degrees corresponds to the unit of $\mathcal{A}$ under the
identification of the piece of degree zero with $\mathcal{A}_0$. -/
theorem doubledOne_eval (W : Cᵒᵖ) :
    A.doubledOne.eval W = (A.doubledPieceIso 0 0 rfl).inv.val.app W (A.one.eval W) :=
  rfl

/-- The unit for the doubled degrees is a left unit for the product. -/
theorem doubledOne_mul (i : ℤ) (W : Cᵒᵖ) (x : (A.doubledPiece i).val.obj W) :
    (A.doubledMul 0 i i (zero_add i)).app W (A.doubledOne.eval W) x = x := by
  by_cases hi : Even i
  · obtain ⟨i', hi'⟩ := hi
    rw [A.doubledMul_app 0 i i 0 i' i' _ rfl (by lia) (by lia), doubledOne_eval,
      doubledPieceIso_inv_hom_apply, one_mulOfEq, doubledPieceIso_hom_inv_apply]
  · exact (A.subsingleton_doubledPiece i hi W).elim _ _

/-- The unit for the doubled degrees is a right unit for the product. -/
theorem doubledMul_one (i : ℤ) (W : Cᵒᵖ) (x : (A.doubledPiece i).val.obj W) :
    (A.doubledMul i 0 i (add_zero i)).app W x (A.doubledOne.eval W) = x := by
  by_cases hi : Even i
  · obtain ⟨i', hi'⟩ := hi
    rw [A.doubledMul_app i 0 i i' 0 i' _ (by lia) rfl (by lia), doubledOne_eval,
      doubledPieceIso_inv_hom_apply, mulOfEq_one, doubledPieceIso_hom_inv_apply]
  · exact (A.subsingleton_doubledPiece i hi W).elim _ _

end GradedAlgebra

end SheafOfModules
