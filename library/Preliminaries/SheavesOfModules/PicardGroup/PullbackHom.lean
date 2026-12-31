/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardGroup/PullbackHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.PicardGroup.Pullback

/-!
# The homomorphism of Picard groups of a morphism of schemes

## Main definitions

* `DCAG.SheafOfModules.pullbackPicardHom`: the homomorphism `φ^* : Pic(Y) → Pic(X)`.
* `DCAG.SheafOfModules.picardGroupAddEquivOfIso`: the isomorphism of Picard groups of an isomorphism
  of schemes, by inverse image along the inverse.

## Main results

* `DCAG.SheafOfModules.pullbackPicardHom_picardClass`: the homomorphism `φ^*` sends the class of `L`
  to the class of `φ^* L`.
* `DCAG.SheafOfModules.pullbackPicardHom_comp`: the homomorphism `(φ ≫ ψ)^*` is `φ^* ∘ ψ^*`.
* `DCAG.SheafOfModules.pullbackPicardHom_id`: the homomorphism `𝟙^*` is the identity.

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.SheafOfModules

variable {X Y Z : AlgebraicGeometry.Scheme.{u}}

/-- The inverse image of a Picard class along `φ : X ⟶ Y`. -/
def pullbackPicardFun (φ : X ⟶ Y) (x : Y.picardGroup) : X.picardGroup :=
  pullbackPicardClass φ (Classical.choose (exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf x))
    (Classical.choose (Classical.choose_spec
      (exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf x)))

/-- The inverse image of the class of `L` is the class of `φ^* L`. -/
theorem pullbackPicardFun_picardClass (φ : X ⟶ Y)
    (L : _root_.SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (hL : IsInvertible Y.presheaf Y.ringCatIsSheaf L) :
    pullbackPicardFun φ (Y.picardClass L hL) = pullbackPicardClass φ L hL := by
  have h := Classical.choose_spec (Classical.choose_spec
    (exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf (Y.picardClass L hL)))
  obtain ⟨e⟩ := (picardClass_eq_iff Y.presheaf Y.ringCatIsSheaf _ _ _ _).mp h
  exact pullbackPicardClass_congr φ _ _ _ _ e

/-- The homomorphism `φ^* : Pic(Y) → Pic(X)`. -/
def pullbackPicardHom (φ : X ⟶ Y) : Y.picardGroup →+ X.picardGroup :=
  AddMonoidHom.mk' (pullbackPicardFun φ) fun x y ↦ by
    obtain ⟨L, hL, rfl⟩ := exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf x
    obtain ⟨N, hN, rfl⟩ := exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf y
    have hLN := isInvertible_schemeTensor Y L N hL hN
    have h := Y.picardClass_tensorSheaf L N hL hN hLN
    change pullbackPicardFun φ (Y.picardClass L hL + Y.picardClass N hN) =
      pullbackPicardFun φ (Y.picardClass L hL) + pullbackPicardFun φ (Y.picardClass N hN)
    exact (congrArg (pullbackPicardFun φ) h).trans
      ((pullbackPicardFun_picardClass φ (schemeTensor Y L N) hLN).trans
        ((pullbackPicardClass_tensorSheaf φ L N hL hN hLN).trans
          (congrArg₂ (· + ·) (pullbackPicardFun_picardClass φ L hL).symm
            (pullbackPicardFun_picardClass φ N hN).symm)))

/-- The homomorphism `φ^*` sends the class of `L` to the class of `φ^* L`. -/
@[simp]
theorem pullbackPicardHom_picardClass (φ : X ⟶ Y)
    (L : _root_.SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (hL : IsInvertible Y.presheaf Y.ringCatIsSheaf L) :
    pullbackPicardHom φ (Y.picardClass L hL) = pullbackPicardClass φ L hL :=
  pullbackPicardFun_picardClass φ L hL

/-- The homomorphism `(φ ≫ ψ)^*` is `φ^* ∘ ψ^*`. -/
theorem pullbackPicardHom_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    pullbackPicardHom (φ ≫ ψ) = (pullbackPicardHom φ).comp (pullbackPicardHom ψ) := by
  ext x
  obtain ⟨L, hL, rfl⟩ := exists_picardClass_eq Z.presheaf Z.ringCatIsSheaf x
  have := hL
  have hψ : IsInvertible Y.presheaf Y.ringCatIsSheaf
      ((RingedSpaceModuleAdjunction.modulePullback ψ.toLRSHom.toShHom).obj L) :=
    DCAG.RingedSpace.modulePullback_isInvertible _ L
  exact (pullbackPicardHom_picardClass (φ ≫ ψ) L hL).trans
    ((pullbackPicardClass_comp φ ψ L hL hψ).trans
      ((pullbackPicardHom_picardClass φ _ hψ).symm.trans
        (congrArg (pullbackPicardHom φ) (pullbackPicardHom_picardClass ψ L hL).symm)))

/-- The homomorphism `𝟙^*` is the identity. -/
theorem pullbackPicardHom_id (X : AlgebraicGeometry.Scheme.{u}) :
    pullbackPicardHom (𝟙 X) = AddMonoidHom.id X.picardGroup := by
  ext x
  obtain ⟨L, hL, rfl⟩ := exists_picardClass_eq X.presheaf X.ringCatIsSheaf x
  exact (pullbackPicardHom_picardClass (𝟙 X) L hL).trans (pullbackPicardClass_id L hL)

/-- The class `(φ ≫ ψ)^* x` is `φ^* (ψ^* x)`. -/
theorem pullbackPicardHom_comp_apply (φ : X ⟶ Y) (ψ : Y ⟶ Z) (x : Z.picardGroup) :
    pullbackPicardHom (φ ≫ ψ) x = pullbackPicardHom φ (pullbackPicardHom ψ x) :=
  DFunLike.congr_fun (pullbackPicardHom_comp φ ψ) x

/-- The isomorphism of Picard groups of an isomorphism of schemes, by inverse image along the
inverse. -/
def picardGroupAddEquivOfIso (e : X ≅ Y) : X.picardGroup ≃+ Y.picardGroup where
  toFun := pullbackPicardHom e.inv
  invFun := pullbackPicardHom e.hom
  left_inv x := by
    rw [← pullbackPicardHom_comp_apply, e.hom_inv_id, pullbackPicardHom_id, AddMonoidHom.id_apply]
  right_inv x := by
    rw [← pullbackPicardHom_comp_apply, e.inv_hom_id, pullbackPicardHom_id, AddMonoidHom.id_apply]
  map_add' := map_add _

/-- The isomorphism `picardGroupAddEquivOfIso e` is the inverse image along `e.inv`. -/
@[simp]
theorem picardGroupAddEquivOfIso_apply (e : X ≅ Y) (x : X.picardGroup) :
    picardGroupAddEquivOfIso e x = pullbackPicardHom e.inv x :=
  rfl

end DCAG.SheafOfModules

end
