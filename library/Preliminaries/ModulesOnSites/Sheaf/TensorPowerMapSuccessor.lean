/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerMapSuccessor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.Equivalence.PowIntertwinerSucc
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestriction

/-!
# Tensor powers along a functor and the successor

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u v' u' w

namespace DCAG.Equivalence

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]

/-- Two commutative squares compose to one. -/
private theorem comp_map_transfer {V : Type u} [Category.{v} V] {V' : Type u'}
    [Category.{v'} V'] (F : V ⥤ V') {A₁ A₂ A₃ : V} {W X Y Z : V'} {a : W ⟶ X} {b : X ⟶ Y}
    {k : Y ⟶ Z} {c : W ⟶ F.obj A₁} {x : A₁ ⟶ A₂} {y : A₂ ⟶ A₃} {f : F.obj A₂ ⟶ Y}
    {h : F.obj A₃ ⟶ Z} (h₁ : a ≫ b = c ≫ F.map x ≫ f) (h₂ : F.map y ≫ h = f ≫ k) :
    a ≫ b ≫ k = c ≫ F.map (x ≫ y) ≫ h := by
  rw [F.map_comp, Category.assoc, h₂, reassoc_of% h₁]

end DCAG.Equivalence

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
  (R : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⥤
    _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O' hO'))
  (L : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
  [((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).IsEquivalence]
  [((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w}
      ⟨O', Presheaf.isSheaf_of_isSheaf_comp K O' (forget₂ CommRingCat RingCat) hO'⟩).flip.obj
        (R.obj L)).IsEquivalence]

/-- The isomorphisms `R(L^{⊗ n}) ≅ R(L)^{⊗ n}` respect `L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}`. -/
theorem mapTensorPowerIso_tensorPowerSuccIso (α : TensorComparison O hO O' hO' R L)
    (hunit : R.obj (_root_.SheafOfModules.unit
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) ≅
      _root_.SheafOfModules.unit
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf O' hO')) (n : ℤ) :
    R.map (tensorPowerSuccIso O hO L n).hom ≫
        (mapTensorPowerIso O hO O' hO' R L α hunit (n + 1)).hom =
      (α (tensorPower O hO L n)).hom ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w}
      ⟨O', Presheaf.isSheaf_of_isSheaf_comp K O' (forget₂ CommRingCat RingCat) hO'⟩).flip.obj
        (R.obj L)).map
            (mapTensorPowerIso O hO O' hO' R L α hunit n).hom ≫
          (tensorPowerSuccIso O' hO' (R.obj L) n).hom := by
  have hsq := DCAG.Equivalence.powIntertwineObj_succIso
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).asEquivalence
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w}
      ⟨O', Presheaf.isSheaf_of_isSheaf_comp K O' (forget₂ CommRingCat RingCat) hO'⟩).flip.obj
        (R.obj L)).asEquivalence R (fun M ↦ α M) n
    (_root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
  have hnat := DCAG.Equivalence.powSuccIso_naturality
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w}
      ⟨O', Presheaf.isSheaf_of_isSheaf_comp K O' (forget₂ CommRingCat RingCat) hO'⟩).flip.obj
        (R.obj L)).asEquivalence n hunit.hom
  exact DCAG.Equivalence.comp_map_transfer
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w}
      ⟨O', Presheaf.isSheaf_of_isSheaf_comp K O' (forget₂ CommRingCat RingCat) hO'⟩).flip.obj
        (R.obj L)).asEquivalence.functor hsq hnat

end DCAG.SheafOfModules.TensorPower
