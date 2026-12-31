/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Invertible
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerCongr
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafOverSlice
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod

/-!
# The sum of the tensor powers of an invertible sheaf of modules is quasi-coherent

## References

* [Stacks Project, Tag 01CL](https://stacks.math.columbia.edu/tag/01CL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace DCAG.SheafOfModules.TensorPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ Y : C, HasSheafify (J.over Y) AddCommGrpCat.{w}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
  (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
  [IsInvertible O hO L]

/-- If `L|_U ≅ O|_U`, then `L^{⊗ n}|_U ≅ O|_U`. -/
def overTensorPowerUnitIso (U : C)
    (e : L.over U ≅ SheafOfModules.unit ((TensorSheafification.structureSheaf O hO).over U))
    (n : ℤ) :
    (tensorPower O hO L n).over U ≅
      SheafOfModules.unit ((TensorSheafification.structureSheaf O hO).over U) := by
  haveI : IsInvertible ((Over.forget U).op ⋙ O) (sliceStructureIsSheaf O hO U)
      (SheafOfModules.unit ((TensorSheafification.structureSheaf O hO).over U)) :=
    isInvertible_unit _ _
  haveI : ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, w, w, w} (J := J.over U)
      ⟨(Over.forget U).op ⋙ O, Presheaf.isSheaf_of_isSheaf_comp _ ((Over.forget U).op ⋙ O)
        (forget₂ CommRingCat RingCat) (sliceStructureIsSheaf O hO U)⟩).flip.obj
        (SheafOfModules.unit ((TensorSheafification.structureSheaf O hO).over U))).IsEquivalence :=
    isEquivalence_tensorRightFunctor _ _ _
  haveI : IsInvertible ((Over.forget U).op ⋙ O) (sliceStructureIsSheaf O hO U)
      ((whiskerRestriction O hO (Over.forget U)).obj L) :=
    isInvertible_of_iso _ _ e.symm
  haveI : ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, w, w, w} (J := J.over U)
      ⟨(Over.forget U).op ⋙ O, Presheaf.isSheaf_of_isSheaf_comp _ ((Over.forget U).op ⋙ O)
        (forget₂ CommRingCat RingCat) (sliceStructureIsSheaf O hO U)⟩).flip.obj
        ((whiskerRestriction O hO (Over.forget U)).obj L)).IsEquivalence :=
    isEquivalence_tensorRightFunctor _ _ _
  haveI : IsInvertible ((Over.forget U).op ⋙ O) (sliceStructureIsSheaf O hO U) (L.over U) :=
    isInvertible_of_iso _ _ e.symm
  haveI : ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, w, w, w} (J := J.over U)
      ⟨(Over.forget U).op ⋙ O, Presheaf.isSheaf_of_isSheaf_comp _ ((Over.forget U).op ⋙ O)
        (forget₂ CommRingCat RingCat) (sliceStructureIsSheaf O hO U)⟩).flip.obj
        (L.over U)).IsEquivalence :=
    isEquivalence_tensorRightFunctor _ _ _
  exact overTensorPowerIso O hO U L n ≪≫
    tensorPowerCongr ((Over.forget U).op ⋙ O) (sliceStructureIsSheaf O hO U) e n ≪≫
    unitTensorPowerIso ((Over.forget U).op ⋙ O) (sliceStructureIsSheaf O hO U) n

/-- If `L|_U ≅ O|_U`, then `L^{⊗ n}|_U` has a presentation. -/
def overTensorPowerPresentation (U : C)
    (e : L.over U ≅ SheafOfModules.unit ((TensorSheafification.structureSheaf O hO).over U))
    (n : ℤ) : ((tensorPower O hO L n).over U).Presentation :=
  DCAG.SheafOfModules.presentationOfIso
    (overTensorPowerUnitIso O hO L U e n).symm DCAG.SheafOfModules.presentationUnit

/-- The coproduct of the `L^{⊗ n}` for all integers `n` is quasi-coherent, if `L` is locally
trivial. -/
theorem isQuasicoherent_coprod_tensorPower [HasBinaryProducts C]
    [Invertible.IsLocallyTrivial L] :
    (∐ fun n : ℤ ↦ tensorPower O hO L n).IsQuasicoherent := by
  obtain ⟨I, X, hX, e⟩ := Invertible.IsLocallyTrivial.exists_trivializing_cover (M := L)
  exact SheafOfModules.isQuasicoherent_coprod_of_small X hX fun i n ↦
    overTensorPowerPresentation O hO L (X i) (e i).some n

end DCAG.SheafOfModules.TensorPower
