/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerIntegerCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCommutativity
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced

/-!
# The multiplication of the tensor powers of an invertible sheaf of modules

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u w

namespace DCAG.SheafOfModules.TensorPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- A coherent system of isomorphisms `L^{⊗ n} ⊗ L^{⊗ m} ≅ L^{⊗ (n + m)}`. -/
noncomputable def tensorPowerCoherence
    (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L] : TensorPowerCoherence O hO L :=
  Classical.choice (tensorPowerCoherence_exists O hO L)

/-- The isomorphism `L^{⊗ n} ⊗ L^{⊗ m} ≅ L^{⊗ (n + m)}`. -/
noncomputable def coherentMulIso
    (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L] (n m : ℤ) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        ((tensorPower O hO L n))).obj ((tensorPower O hO L m))) ≅
      tensorPower O hO L (n + m) :=
  (tensorPowerCoherence O hO L).mulIso n m

/-- `coherentMulIso` for `0` and `n` is the left unitor. -/
@[simp↓]
theorem coherentMulIso_zero_left
    (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L] (n : ℤ) :
    coherentMulIso O hO L 0 n ≪≫ tensorPowerReindex O hO L (Int.zero_add n) =
      Invertible.tensorProductLeftUnitor O hO (tensorPower O hO L n) :=
  ((tensorPowerCoherence O hO L).mul_zero_left n).trans
    (tensorSheafLeftUnitor_eq_tensorProductLeftUnitor O hO _)

/-- `coherentMulIso` for `n` and `0` is the right unitor. -/
@[simp↓]
theorem coherentMulIso_zero_right
    (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L] (n : ℤ) :
    coherentMulIso O hO L n 0 ≪≫ tensorPowerReindex O hO L (Int.add_zero n) =
      Invertible.tensorProductRightUnitor O hO (tensorPower O hO L n) :=
  ((tensorPowerCoherence O hO L).mul_zero_right n).trans
    (tensorLeftFunctorObjUnitIso_eq_tensorProductRightUnitor O hO _)

/-- `coherentMulIso` for `n` and `1` is `L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}`. -/
@[simp↓]
theorem coherentMulIso_one_right
    (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L] (n : ℤ) :
    coherentMulIso O hO L n 1 =
      Invertible.tensorProductIso O hO (Iso.refl _) (tensorPowerOneIso O hO L) ≪≫
        tensorPowerSuccIso O hO L n :=
  (tensorPowerCoherence O hO L).mul_one_right n

/-- The multiplication of tensor powers is associative. -/
theorem coherentMulIso_assoc
    (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L] (n m k : ℤ) :
    Invertible.tensorProductIso O hO (coherentMulIso O hO L n m) (Iso.refl _) ≪≫
        coherentMulIso O hO L (n + m) k =
      Invertible.tensorProductAssociator O hO
          (tensorPower O hO L n) (tensorPower O hO L m) (tensorPower O hO L k) ≪≫
        Invertible.tensorProductIso O hO (Iso.refl _) (coherentMulIso O hO L m k) ≪≫
        coherentMulIso O hO L n (m + k) ≪≫
        tensorPowerReindex O hO L (Int.add_assoc n m k).symm :=
  ((tensorPowerCoherence O hO L).mul_assoc n m k).trans
    (congrArg (· ≪≫ _) (tensorSheafAssociator_eq_tensorProductAssociator O hO _ _ _))

/-- The multiplication of tensor powers is commutative. -/
theorem coherentMulIso_comm
    (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L] (n m : ℤ) :
    coherentMulIso O hO L n m =
      Invertible.tensorProductBraiding O hO (tensorPower O hO L n) (tensorPower O hO L m) ≪≫
        coherentMulIso O hO L m n ≪≫
        tensorPowerReindex O hO L (Int.add_comm m n) :=
  (tensorPowerCoherence O hO L).mul_comm n m

end DCAG.SheafOfModules.TensorPower
