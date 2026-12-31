/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SectionPowerMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Powers of a global section of an invertible module

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01XR](https://stacks.math.columbia.edu/tag/01XR)
-/

@[expose] public noncomputable section

namespace DCAG.SheafOfModules

open CategoryTheory

universe v u w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
  [((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w}
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
      L).IsEquivalence]

/-- The morphism `O ⟶ L^{⊗ (n + 1)}` of `t ⊗ s`, for `t : O ⟶ L^{⊗ n}` and a global section `s` of
`L`. -/
def sectionPowerSucc (s : L.sections) (n : ℤ)
    (t : SheafOfModules.unit (TensorSheafification.structureSheaf O hO) ⟶
      TensorPower.tensorPower O hO L n) :
    SheafOfModules.unit (TensorSheafification.structureSheaf O hO) ⟶
      TensorPower.tensorPower O hO L (n + 1) :=
  t ≫ ((tensorLeftFunctorObjUnitIso O hO (TensorPower.tensorPower O hO L n)).inv ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj
          (TensorPower.tensorPower O hO L n)).map
        (L.unitHomEquiv.symm s)) ≫
    (TensorPower.tensorPowerSuccIso O hO L n).hom

/-- The morphism `O ⟶ L^{⊗ n}` of the `n`-th power of a global section `s` of `L`. -/
def sectionPowerHom (s : L.sections) : (n : ℕ) →
    (SheafOfModules.unit (TensorSheafification.structureSheaf O hO) ⟶
      TensorPower.tensorPower O hO L n)
  | 0 => 𝟙 _
  | n + 1 => sectionPowerSucc O hO L s n (sectionPowerHom s n)

/-- The morphism `F ⟶ F ⊗ L^{⊗ n}`, `m ↦ m ⊗ t`, of a morphism `t : O ⟶ L^{⊗ n}`. -/
def sectionPowerAction
    (F : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) (n : ℤ)
    (t : SheafOfModules.unit (TensorSheafification.structureSheaf O hO) ⟶
      TensorPower.tensorPower O hO L n) :
    F ⟶ (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        (F)).obj ((TensorPower.tensorPower O hO L n))) :=
  (tensorLeftFunctorObjUnitIso O hO F).inv ≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj F).map t

end DCAG.SheafOfModules
