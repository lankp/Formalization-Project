/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower
public import Preliminaries.SheavesOfModules.Divisors.TensorPower

/-!
# Tensoring by an invertible sheaf of modules

## Main results

* `DCAG.SheafOfModules.isEquivalence_tensorRightFunctor_of_isInvertible`: tensoring on the right by
  an invertible sheaf of modules is an equivalence.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory

universe v u w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Tensoring on the right by an invertible sheaf of modules is an equivalence. -/
instance isEquivalence_tensorRightFunctor_of_isInvertible
    (L : _root_.SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [DCAG.SheafOfModules.IsInvertible O hO L] :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).IsEquivalence :=
  DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor O hO L

end DCAG.SheafOfModules

end
