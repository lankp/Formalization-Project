/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerCongr.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.Equivalence.PowIntertwiner
public import Preliminaries.Categories.Equivalence.PowObjIsoSelf
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Tensor powers of isomorphic invertible modules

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

/-- An isomorphism `L ≅ L'` of invertible modules defines isomorphisms `L^{⊗ n} ≅ L'^{⊗ n}`. -/
noncomputable def tensorPowerCongr
    {L L' : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)}
    [((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).IsEquivalence]
    [((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L').IsEquivalence] (e : L ≅ L') (n : ℤ) :
    tensorPower O hO L n ≅ tensorPower O hO L' n :=
  DCAG.Equivalence.powIntertwineObj ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).asEquivalence
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L').asEquivalence (𝟭 _)
    (fun M ↦ ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj M).mapIso e) n
    (_root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))

/-- The tensor powers of the structure sheaf are the structure sheaf. -/
noncomputable def unitTensorPowerIso
    [((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
        hO))).IsEquivalence] (n : ℤ) :
    tensorPower O hO (_root_.SheafOfModules.unit
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) n ≅
      _root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
  DCAG.Equivalence.powObjIsoSelf
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
        hO))).asEquivalence
    (fun M ↦ tensorLeftFunctorObjUnitIso O hO M) n
    (_root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))

end DCAG.SheafOfModules.TensorPower
