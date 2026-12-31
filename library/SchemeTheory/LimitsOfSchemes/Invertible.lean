/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/Invertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.PullbackTensor.StalkFormula
public import SchemeTheory.PropertiesOfSchemes.TensorFinitePresentation.Basic

/-!
# Tensor products of modules on schemes

The tensor product of modules on a scheme commutes with pullback, and that of two modules of finite
presentation is of finite presentation.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso`: `f^*(F ⊗ G) ≅ f^*F ⊗ f^*G`.
* `DCAG.SheafOfModules.Invertible.tensorLeftFunctorSwap`: the tensor product is symmetric.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_tensorSheaf`: tensor products of modules
  of finite presentation are of finite presentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory TopologicalSpace
open DCAG.SheafOfModules (IsInvertible)

universe v u w

namespace DCAG.SheafOfModules.Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules

/-- The sheafified tensor product is symmetric. -/
noncomputable def tensorLeftFunctorSwap
    (L N : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj N).obj L ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj L).obj N :=
  (DCAG.SheafOfModules.Tensor.sheafification
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).mapIso
      (β_ N.val L.val :)

/-- If `L ⊗ N` is isomorphic to the structure sheaf, then `N` is invertible. -/
theorem isInvertible_of_tensor_iso_unit_right
    {L N : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)}
    (e : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj L).obj N ≅
      _root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    DCAG.SheafOfModules.IsInvertible O hO N :=
  DCAG.SheafOfModules.isInvertible_of_tensor_iso_unit O hO (tensorLeftFunctorSwap O hO L N ≪≫ e)

end DCAG.SheafOfModules.Invertible

namespace DCAG.AlgebraicGeometry.ModuleLimits

/-- For a morphism of schemes `f : X ⟶ Y`, the pullback of a tensor product:
`f^*(F ⊗_{𝒪_Y} G) ≅ f^*F ⊗_{𝒪_X} f^*G`. -/
noncomputable def pullbackTensorIso {X Y : Scheme.{u}} (f : X ⟶ Y) (F G : Y.Modules) :
    (Scheme.Modules.pullback f).obj
        ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨Y.sheaf.obj,
          Presheaf.isSheaf_of_isSheaf_comp _ (Y.sheaf.obj) (forget₂ CommRingCat RingCat)
            (Y.ringCatSheaf.property)⟩).obj (F)).obj (G))) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.sheaf.obj,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.sheaf.obj) (forget₂ CommRingCat RingCat)
          (X.ringCatSheaf.property)⟩).obj
        (((Scheme.Modules.pullback f).obj F))).obj (((Scheme.Modules.pullback f).obj G))) :=
  DCAG.RingedSpace.pullbackTensorIsoApp f.toLRSHom.toShHom F G

/-- A free module sheaf on a finite index type is of finite presentation. -/
theorem isFinitePresentation_free_of_finite (X : Scheme.{u}) (ι : Type u) [Finite ι] :
    (_root_.SheafOfModules.free (R := X.ringCatSheaf) ι).IsFinitePresentation := by
  let q := (_root_.SheafOfModules.free.generatingSections
    (R := X.ringCatSheaf) ι).localGeneratorsData.quasiCoherentData
  refine { exists_quasicoherentData := ⟨q, { isFinite_presentation := fun i ↦ ⟨?_, ⟨?_⟩⟩ }⟩ }
  · change ((_root_.SheafOfModules.free.generatingSections
      (R := X.ringCatSheaf) ι).localGeneratorsData.generators i).IsFiniteType
    exact ⟨inferInstanceAs (Finite ι)⟩
  · exact inferInstanceAs (Finite (ULift Empty))

/-- The structure sheaf of a scheme, as a module over itself, is of finite presentation. -/
theorem isFinitePresentation_unit (X : Scheme.{u}) :
    (_root_.SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation :=
  (_root_.SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
    (coproductUniqueIso fun _ : PUnit ↦ _root_.SheafOfModules.unit X.ringCatSheaf)
    (isFinitePresentation_free_of_finite X PUnit)

/-- The tensor product of two finitely presented module sheaves on a scheme is of finite
presentation. -/
theorem isFinitePresentation_tensorSheaf (X : Scheme.{u}) (F G : X.Modules)
    (hF : F.IsFinitePresentation) (hG : G.IsFinitePresentation) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.sheaf.obj,
      Presheaf.isSheaf_of_isSheaf_comp _ (X.sheaf.obj) (forget₂ CommRingCat RingCat)
        (X.ringCatSheaf.property)⟩).obj (F)).obj (G))).IsFinitePresentation := by
  change ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X.toRingedSpace)).presheaf,
    ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj (G))).IsFinitePresentation
  exact @AlgebraicGeometry.SheafOfModules.tensorSheaf_isFinitePresentation
    X.toRingedSpace F G hF hG

end DCAG.AlgebraicGeometry.ModuleLimits
