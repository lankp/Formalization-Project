/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/AssociatedSheaf/TensorNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.AssociatedSheaf.Tensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos

/-!
# Naturality of the tensor product of associated sheaves

## Main results

* `DCAG.AssociatedSheaf.assocTensorIso_naturality_left`: the isomorphism `ℱ_{M ⊗ N} ≅ ℱ_M ⊗ ℱ_N` is
  natural in `M`.
* `DCAG.AssociatedSheaf.assocTensorIso_naturality_right`: the isomorphism `ℱ_{M ⊗ N} ≅ ℱ_M ⊗ ℱ_N` is
  natural in `N`.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
  TopologicalSpace

namespace DCAG.AssociatedSheaf

universe u

attribute [local instance] hasModuleSheafify moduleSheafifyWEqualsLocallyBijective

attribute [local implicit_reducible] structureSheafRing
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
  DCAG.SheafOfModules.TensorSheafification.sheafify
  DCAG.SheafOfModules.TensorSheafification.tensorUnitMap
  DCAG.SheafOfModules.TensorSheafification.toSheafify
  _root_.SheafOfModules.forget _root_.PresheafOfModules.restrictScalars
  _root_.PresheafOfModules.toPresheaf _root_.PresheafOfModulesOfCommRing.Monoidal.tensorObj
  _root_.PresheafOfModules.tensorObj

variable (X : RingedSpace.{u, u}) {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤))

/-- Two additive maps out of `A ⊗ (M ⊗ N)` are equal if they are equal on the elements `a ⊗ (m ⊗
n)`. -/
private theorem apply_eq_of_tmul_tmul {R S A M N G F : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommMonoid A] [Module S A] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [Module S (TensorProduct R M N)] [AddCommMonoid G]
    [FunLike F (TensorProduct S A (TensorProduct R M N)) G]
    [AddMonoidHomClass F (TensorProduct S A (TensorProduct R M N)) G] (φ ψ : F)
    (h : ∀ (a : A) (m : M) (n : N),
      φ (a ⊗ₜ[S] (m ⊗ₜ[R] n)) = ψ (a ⊗ₜ[S] (m ⊗ₜ[R] n)))
    (x : TensorProduct S A (TensorProduct R M N)) : φ x = ψ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a z =>
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [TensorProduct.tmul_add, map_add, map_add, hz, hw]
    | tmul m n => exact h a m n

/-- The isomorphism `associatedPresheafTensorIso` is natural in `M`. -/
theorem associatedPresheafTensorIso_naturality_left {M M' : ModuleCat.{u} R}
    (f : M ⟶ M') (N : ModuleCat.{u} R) :
    letI : MonoidalCategory (PresheafOfModules.{u} (structureSheafRing X).obj) :=
      PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
    (associatedPresheafFunctor X α).map (f ▷ N) ≫ (associatedPresheafTensorIso X α M' N).hom =
      (associatedPresheafTensorIso X α M N).hom ≫
        ((associatedPresheafFunctor X α).map f ▷ associatedPresheaf X α N) := by
  refine PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  let := ((globalSectionsMap X α).app U).hom.toAlgebra
  let : Module ↑((constantRingPresheaf X R).obj U) (TensorProduct R M N) :=
    ((constantModulePresheaf X (M ⊗ N)).obj U).isModule
  refine apply_eq_of_tmul_tmul _ _ ?_ x
  exact fun _ _ _ ↦ rfl

/-- The isomorphism `associatedPresheafTensorIso` is natural in `N`. -/
theorem associatedPresheafTensorIso_naturality_right (M : ModuleCat.{u} R)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    letI : MonoidalCategory (PresheafOfModules.{u} (structureSheafRing X).obj) :=
      PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
    (associatedPresheafFunctor X α).map (M ◁ g) ≫ (associatedPresheafTensorIso X α M N').hom =
      (associatedPresheafTensorIso X α M N).hom ≫
        (associatedPresheaf X α M ◁ (associatedPresheafFunctor X α).map g) := by
  refine PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  let := ((globalSectionsMap X α).app U).hom.toAlgebra
  let : Module ↑((constantRingPresheaf X R).obj U) (TensorProduct R M N') :=
    ((constantModulePresheaf X (M ⊗ N')).obj U).isModule
  let : Module ↑((constantRingPresheaf X R).obj U) (TensorProduct R M N) :=
    ((constantModulePresheaf X (M ⊗ N)).obj U).isModule
  refine apply_eq_of_tmul_tmul _ _ ?_ x
  exact fun _ _ _ ↦ rfl

/-- The isomorphism of `ℱ_{M ⊗ N}` with the sheafification of the presheaf tensor product of `ℱ_M`
and `ℱ_N`. -/
private def sheafifyTensorIso (M N : ModuleCat.{u} R) :
    associatedSheaf X α (M ⊗ N) ≅
      (DCAG.SheafOfModules.TensorSheafification.sheafify X.presheaf
        (structureSheafRing X).property).obj
        (PresheafOfModules.tensorObj (O := X.presheaf)
          (associatedSheaf X α M).val (associatedSheaf X α N).val) :=
  (DCAG.SheafOfModules.TensorSheafification.sheafify X.presheaf
      (structureSheafRing X).property).mapIso (associatedPresheafTensorIso X α M N) ≪≫
    DCAG.SheafOfModules.TensorSheafification.tensorSheafifyIso X.presheaf
      (structureSheafRing X).property (associatedPresheaf X α M) (associatedPresheaf X α N)

/-- The isomorphism `associatedSheafTensorIso` is the composition of `sheafifyTensorIso` with
`sheafificationIso`. -/
private theorem associatedSheafTensorIso_hom (M N : ModuleCat.{u} R) :
    (associatedSheafTensorIso X α M N).hom = (sheafifyTensorIso X α M N).hom ≫
      (DCAG.SheafOfModules.Tensor.sheafificationIso ⟨X.presheaf, X.IsSheaf⟩).hom.app
        (PresheafOfModules.tensorObj (O := X.presheaf)
          (associatedSheaf X α M).val (associatedSheaf X α N).val) :=
  rfl

/-- The morphism from `ℱ_M`, as a presheaf, to its sheafification is natural in `M`. -/
private theorem toSheafify_app_map {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (U : (TopologicalSpace.Opens X.carrier)ᵒᵖ) (m : (associatedPresheaf X α M).obj U) :
    PresheafOfModules.Hom.app (DCAG.SheafOfModules.TensorSheafification.toSheafify X.presheaf
        (structureSheafRing X).property (associatedPresheaf X α M')) U
        (PresheafOfModules.Hom.app ((associatedPresheafFunctor X α).map (X := M) (Y := M') f) U m) =
      PresheafOfModules.Hom.app ((SheafOfModules.forget (structureSheafRing X) ⋙
          PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)).map
        (X := (associatedSheafFunctor.{u, u} X α).obj M)
        (Y := (associatedSheafFunctor.{u, u} X α).obj M')
        ((associatedSheafFunctor.{u, u} X α).map (X := M) (Y := M') f)) U
        (PresheafOfModules.Hom.app (DCAG.SheafOfModules.TensorSheafification.toSheafify X.presheaf
          (structureSheafRing X).property (associatedPresheaf X α M)) U m) :=
  congrArg
    (fun φ : associatedPresheaf X α M ⟶
      (SheafOfModules.forget (structureSheafRing X) ⋙
        PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)).obj
        ((associatedSheafFunctor.{u, u} X α).obj M') ↦ PresheafOfModules.Hom.app φ U m)
    ((DCAG.SheafOfModules.TensorSheafification.sheafifyAdjunction X.presheaf
      (structureSheafRing X).property).unit.naturality
      (X := associatedPresheaf X α M) (Y := associatedPresheaf X α M')
      ((associatedPresheafFunctor X α).map (X := M) (Y := M') f))

/-- The morphism `tensorUnitMap` is natural in the first module. -/
private theorem commSq_tensorUnitMap_left {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (N : ModuleCat.{u} R) :
    letI : MonoidalCategory (PresheafOfModules.{u} (structureSheafRing X).obj) :=
      PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
    CommSq
      ((associatedPresheafFunctor X α).map (X := M) (Y := M') f ▷ associatedPresheaf X α N)
      (DCAG.SheafOfModules.TensorSheafification.tensorUnitMap X.presheaf
        (structureSheafRing X).property (associatedPresheaf X α M) (associatedPresheaf X α N))
      (DCAG.SheafOfModules.TensorSheafification.tensorUnitMap X.presheaf
        (structureSheafRing X).property (associatedPresheaf X α M') (associatedPresheaf X α N))
      ((SheafOfModules.forget (structureSheafRing X) ⋙
          PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)).map
          (X := (associatedSheafFunctor.{u, u} X α).obj M)
          (Y := (associatedSheafFunctor.{u, u} X α).obj M')
          ((associatedSheafFunctor.{u, u} X α).map (X := M) (Y := M') f) ▷
        (SheafOfModules.forget (structureSheafRing X) ⋙
          PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)).obj
          ((associatedSheafFunctor.{u, u} X α).obj N)) := by
  let : MonoidalCategory (PresheafOfModules.{u} (structureSheafRing X).obj) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
  refine ⟨PresheafOfModules.hom_ext fun sectionObj ↦
    ModuleCat.tensor_ext (R := X.presheaf.obj sectionObj)
      (M := (associatedPresheaf X α M).obj sectionObj)
      (N := (associatedPresheaf X α N).obj sectionObj) fun leftSection rightSection ↦ ?_⟩
  exact congrArg
    (fun value : ((associatedSheafFunctor.{u, u} X α).obj M').val.obj sectionObj ↦
      TensorProduct.tmul (X.presheaf.obj sectionObj) value
      (PresheafOfModules.Hom.app
        (DCAG.SheafOfModules.TensorSheafification.toSheafify X.presheaf
          (structureSheafRing X).property (associatedPresheaf X α N)) sectionObj rightSection))
    (toSheafify_app_map X α f sectionObj leftSection)

/-- The isomorphism `sheafifyTensorIso` is natural in `M`. -/
private theorem sheafifyTensorIso_naturality_left {M M' : ModuleCat.{u} R}
    (f : M ⟶ M') (N : ModuleCat.{u} R) :
    letI : MonoidalCategory (PresheafOfModules.{u} (structureSheafRing X).obj) :=
      PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
    (associatedSheafFunctor.{u, u} X α).map (X := M ⊗ N) (Y := M' ⊗ N) (f ▷ N) ≫
        (sheafifyTensorIso X α M' N).hom =
      (sheafifyTensorIso X α M N).hom ≫
        (DCAG.SheafOfModules.TensorSheafification.sheafify X.presheaf
          (structureSheafRing X).property).map
          (X := PresheafOfModules.tensorObj (O := X.presheaf)
            ((associatedSheafFunctor.{u, u} X α).obj M).val
            ((associatedSheafFunctor.{u, u} X α).obj N).val)
          (Y := PresheafOfModules.tensorObj (O := X.presheaf)
            ((associatedSheafFunctor.{u, u} X α).obj M').val
            ((associatedSheafFunctor.{u, u} X α).obj N).val)
          ((SheafOfModules.forget (structureSheafRing X) ⋙
              PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)).map
            (X := (associatedSheafFunctor.{u, u} X α).obj M)
            (Y := (associatedSheafFunctor.{u, u} X α).obj M')
            ((associatedSheafFunctor.{u, u} X α).map (X := M) (Y := M') f) ▷
            (SheafOfModules.forget (structureSheafRing X) ⋙
              PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)).obj
              ((associatedSheafFunctor.{u, u} X α).obj N)) := by
  let : MonoidalCategory (PresheafOfModules.{u} (structureSheafRing X).obj) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
  have hT := commSq_tensorUnitMap_left X α f N
  exact (((CommSq.mk (associatedPresheafTensorIso_naturality_left X α f N)).map
    (DCAG.SheafOfModules.TensorSheafification.sheafify X.presheaf
      (structureSheafRing X).property)).vert_comp
    (hT.map (DCAG.SheafOfModules.TensorSheafification.sheafify X.presheaf
      (structureSheafRing X).property))).w

/-- The isomorphism `ℱ_{M ⊗ N} ≅ ℱ_M ⊗ ℱ_N` is natural in `M`. -/
theorem assocTensorIso_naturality_left {M M' : ModuleCat.{u} R}
    (f : M ⟶ M') (N : ModuleCat.{u} R) :
    (associatedSheafFunctor.{u, u} X α).map (f ▷ N) ≫ (associatedSheafTensorIso X α M' N).hom =
      (associatedSheafTensorIso X α M N).hom ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).map
          ((associatedSheafFunctor.{u, u} X α).map f)).app (associatedSheaf X α N) := by
  rw [associatedSheafTensorIso_hom, associatedSheafTensorIso_hom]
  exact (Category.assoc _ _ _).symm.trans <|
    (sheafifyTensorIso_naturality_left X α f N =≫ _).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) ((DCAG.SheafOfModules.Tensor.sheafificationIso
        ⟨X.presheaf, X.IsSheaf⟩).hom.naturality _)).trans (Category.assoc _ _ _).symm

/-- The morphism `tensorUnitMap` is natural in the second module. -/
private theorem commSq_tensorUnitMap_right (M : ModuleCat.{u} R) {N N' : ModuleCat.{u} R}
    (g : N ⟶ N') :
    letI : MonoidalCategory (PresheafOfModules.{u} (structureSheafRing X).obj) :=
      PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
    CommSq
      (associatedPresheaf X α M ◁ (associatedPresheafFunctor X α).map (X := N) (Y := N') g)
      (DCAG.SheafOfModules.TensorSheafification.tensorUnitMap X.presheaf
        (structureSheafRing X).property (associatedPresheaf X α M) (associatedPresheaf X α N))
      (DCAG.SheafOfModules.TensorSheafification.tensorUnitMap X.presheaf
        (structureSheafRing X).property (associatedPresheaf X α M) (associatedPresheaf X α N'))
      ((SheafOfModules.forget (structureSheafRing X) ⋙
          PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)).obj
          ((associatedSheafFunctor.{u, u} X α).obj M) ◁
        (SheafOfModules.forget (structureSheafRing X) ⋙
          PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)).map
          (X := (associatedSheafFunctor.{u, u} X α).obj N)
          (Y := (associatedSheafFunctor.{u, u} X α).obj N')
          ((associatedSheafFunctor.{u, u} X α).map (X := N) (Y := N') g)) := by
  let : MonoidalCategory (PresheafOfModules.{u} (structureSheafRing X).obj) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
  refine ⟨PresheafOfModules.hom_ext fun sectionObj ↦
    ModuleCat.tensor_ext (R := X.presheaf.obj sectionObj)
      (M := (associatedPresheaf X α M).obj sectionObj)
      (N := (associatedPresheaf X α N).obj sectionObj) fun leftSection rightSection ↦ ?_⟩
  exact congrArg
    (fun value : ((associatedSheafFunctor.{u, u} X α).obj N').val.obj sectionObj ↦
      TensorProduct.tmul (X.presheaf.obj sectionObj)
      (PresheafOfModules.Hom.app
        (DCAG.SheafOfModules.TensorSheafification.toSheafify X.presheaf
          (structureSheafRing X).property (associatedPresheaf X α M)) sectionObj leftSection)
      value)
    (toSheafify_app_map X α g sectionObj rightSection)

/-- The isomorphism `sheafifyTensorIso` is natural in `N`. -/
private theorem sheafifyTensorIso_naturality_right (M : ModuleCat.{u} R) {N N' : ModuleCat.{u} R}
    (g : N ⟶ N') :
    letI : MonoidalCategory (PresheafOfModules.{u} (structureSheafRing X).obj) :=
      PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
    (associatedSheafFunctor.{u, u} X α).map (X := M ⊗ N) (Y := M ⊗ N') (M ◁ g) ≫
        (sheafifyTensorIso X α M N').hom =
      (sheafifyTensorIso X α M N).hom ≫
        (DCAG.SheafOfModules.TensorSheafification.sheafify X.presheaf
          (structureSheafRing X).property).map
          (X := PresheafOfModules.tensorObj (O := X.presheaf)
            ((associatedSheafFunctor.{u, u} X α).obj M).val
            ((associatedSheafFunctor.{u, u} X α).obj N).val)
          (Y := PresheafOfModules.tensorObj (O := X.presheaf)
            ((associatedSheafFunctor.{u, u} X α).obj M).val
            ((associatedSheafFunctor.{u, u} X α).obj N').val)
          ((SheafOfModules.forget (structureSheafRing X) ⋙
              PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)).obj
              ((associatedSheafFunctor.{u, u} X α).obj M) ◁
            (SheafOfModules.forget (structureSheafRing X) ⋙
              PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)).map
            (X := (associatedSheafFunctor.{u, u} X α).obj N)
            (Y := (associatedSheafFunctor.{u, u} X α).obj N')
            ((associatedSheafFunctor.{u, u} X α).map (X := N) (Y := N') g)) := by
  let : MonoidalCategory (PresheafOfModules.{u} (structureSheafRing X).obj) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
  have hT := commSq_tensorUnitMap_right X α M g
  exact (((CommSq.mk (associatedPresheafTensorIso_naturality_right X α M g)).map
    (DCAG.SheafOfModules.TensorSheafification.sheafify X.presheaf
      (structureSheafRing X).property)).vert_comp
    (hT.map (DCAG.SheafOfModules.TensorSheafification.sheafify X.presheaf
      (structureSheafRing X).property))).w

/-- The isomorphism `ℱ_{M ⊗ N} ≅ ℱ_M ⊗ ℱ_N` is natural in `N`. -/
theorem assocTensorIso_naturality_right (M : ModuleCat.{u} R) {N N' : ModuleCat.{u} R}
    (g : N ⟶ N') :
    (associatedSheafFunctor.{u, u} X α).map (M ◁ g) ≫ (associatedSheafTensorIso X α M N').hom =
      (associatedSheafTensorIso X α M N).hom ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj
          (associatedSheaf X α M)).map ((associatedSheafFunctor.{u, u} X α).map g) := by
  rw [associatedSheafTensorIso_hom, associatedSheafTensorIso_hom]
  exact (Category.assoc _ _ _).symm.trans <|
    (sheafifyTensorIso_naturality_right X α M g =≫ _).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) ((DCAG.SheafOfModules.Tensor.sheafificationIso
        ⟨X.presheaf, X.IsSheaf⟩).hom.naturality _)).trans (Category.assoc _ _ _).symm

end DCAG.AssociatedSheaf

end
