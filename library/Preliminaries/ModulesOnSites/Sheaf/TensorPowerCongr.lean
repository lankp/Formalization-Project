/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerCongr.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Categories.Equivalence.PowIntertwiner
public import Preliminaries.Categories.Equivalence.PowObjIsoSelf

/-!
# Integer tensor powers depend only on the isomorphism class, and the powers of the unit

Let `O` be a sheaf of commutative rings on a site `(C, J)` and let `L` be a sheaf of `O`-modules
which is invertible, in the sense that tensoring on the right by `L` is an autoequivalence. The
`n`th tensor power `L^{⊗ n}` (`DCAG.SheafOfModules.TensorPower.tensorPower`) is the image of the
structure sheaf under the `n`th power of that autoequivalence, for `n : ℤ`. This file shows that
`L^{⊗ n}` depends only on the isomorphism class of `L`, and that every integer tensor power of the
structure sheaf is the structure sheaf.

## Main definitions

* `DCAG.SheafOfModules.TensorPower.tensorPowerCongr`: the isomorphism `L^{⊗ n} ≅ L'^{⊗ n}`
  induced by an isomorphism `L ≅ L'`, for every integer `n`.
* `DCAG.SheafOfModules.TensorPower.unitTensorPowerIso`: the isomorphism `O^{⊗ n} ≅ O`, for
  every integer `n`.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u w

namespace DCAG.SheafOfModules.TensorPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- **The integer tensor powers of a sheaf of modules depend only on its isomorphism class.** An
isomorphism `L ≅ L'` of invertible sheaves of `O`-modules induces `L^{⊗ n} ≅ L'^{⊗ n}` for every
`n : ℤ`. -/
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
    (fun M => ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj M).mapIso e) n
    (_root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))

/-- **Every integer tensor power of the structure sheaf is the structure sheaf.** The isomorphism
`O^{⊗ n} ≅ O`, for every `n : ℤ`. -/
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
    (fun M => tensorLeftFunctorObjUnitIso O hO M) n
    (_root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))

end DCAG.SheafOfModules.TensorPower

end
