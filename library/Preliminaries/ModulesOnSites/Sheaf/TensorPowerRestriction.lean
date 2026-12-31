/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Categories.Equivalence.PowIntertwiner
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower

/-!
# Tensor powers along a functor that respects tensor products

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u v' u' w

namespace DCAG.SheafOfModules.TensorPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  (O' : Dᵒᵖ ⥤ CommRingCat.{w})
  (hO' : Presheaf.IsSheaf K (ringPresheaf O'))
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}]

/-- Isomorphisms `R(M ⊗ L) ≅ R(M) ⊗ R(L)` for every `M`. -/
def TensorComparison
    (R : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)
      ⥤
      _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O' hO'))
    (L : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
      :=
  ∀ M : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO),
    R.obj (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (J := J)
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj L) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w} (J := K)
        ⟨O', Presheaf.isSheaf_of_isSheaf_comp K O' (forget₂ CommRingCat RingCat) hO'⟩).obj
          (R.obj M)).obj (R.obj L)

variable
  (R : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⥤
    _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O' hO'))
  (L : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
  [((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).IsEquivalence]
  [((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w}
      ⟨O', Presheaf.isSheaf_of_isSheaf_comp K O' (forget₂ CommRingCat RingCat) hO'⟩).flip.obj
        (R.obj L)).IsEquivalence]

/-- If `R(M ⊗ L) ≅ R(M) ⊗ R(L)` and `R(O) ≅ O'`, then `R(L^{⊗ n}) ≅ R(L)^{⊗ n}` for every integer
`n`. -/
noncomputable def mapTensorPowerIso (α : TensorComparison O hO O' hO' R L)
    (hunit : R.obj (_root_.SheafOfModules.unit
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) ≅
      _root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O' hO'))
    (n : ℤ) : R.obj (tensorPower O hO L n) ≅ tensorPower O' hO' (R.obj L) n :=
  DCAG.Equivalence.powIntertwineObj ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).asEquivalence
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w}
      ⟨O', Presheaf.isSheaf_of_isSheaf_comp K O' (forget₂ CommRingCat RingCat) hO'⟩).flip.obj
        (R.obj L)).asEquivalence R (fun M ↦ α M) n
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
        ≪≫
    (tensorPowerEquivalence O' hO' (R.obj L) n).functor.mapIso hunit

/-- `mapTensorPowerIso` for `n = 0` is the isomorphism `R(O) ≅ O'`. -/
theorem mapTensorPowerIso_zero (α : TensorComparison O hO O' hO' R L)
    (hunit : R.obj (_root_.SheafOfModules.unit
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) ≅
      _root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O' hO'))
        :
    mapTensorPowerIso O hO O' hO' R L α hunit 0 = hunit := by
  apply Iso.ext
  change (Iso.refl _).hom ≫ (𝟭 _).map hunit.hom = hunit.hom
  simp

/-- `mapTensorPowerIso` for `n = 1` is `R(O ⊗ L) ≅ R(O) ⊗ R(L) ≅ O' ⊗ R(L)`. -/
theorem mapTensorPowerIso_one (α : TensorComparison O hO O' hO' R L)
    (hunit : R.obj (_root_.SheafOfModules.unit
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) ≅
      _root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O' hO'))
        :
    mapTensorPowerIso O hO O' hO' R L α hunit 1 =
      α (_root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
        hO)) ≪≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w}
      ⟨O', Presheaf.isSheaf_of_isSheaf_comp K O' (forget₂ CommRingCat RingCat) hO'⟩).flip.obj
        (R.obj L)).mapIso hunit :=
  rfl

end DCAG.SheafOfModules.TensorPower
