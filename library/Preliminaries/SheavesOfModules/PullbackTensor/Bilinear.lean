/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackTensor/Bilinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso

/-!
# Inverse images of bilinear maps of sheaves of modules

## Main definitions

* `DCAG.RingedSpace.ofBilinearSheaf`: the morphism `A ⊗ B ⟶ C` of a bilinear map.
* `DCAG.RingedSpace.pullbackBilinearHom`: the morphism `f^* A ⊗ f^* B ⟶ f^* C` of a bilinear map of
  `A` and `B` into `C`.
* `DCAG.RingedSpace.pullbackBilinear`: the inverse image of a bilinear map of `A` and `B` into `C`:
  a bilinear map of `f^* A` and `f^* B` into `f^* C`.

## Main results

* `DCAG.RingedSpace.ofBilinearSheaf_unit_tmul`: the morphism of a bilinear map `β` sends `x ⊗ y` to
  `β x y`.
* `DCAG.RingedSpace.pullbackBilinear_pullbackUnit`: the inverse image of `β` sends the inverse
  images of the sections `a` and `b` to the inverse image of `β a b`.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace PresheafOfModules Opposite
open scoped TensorProduct
universe u

namespace DCAG.RingedSpace
open RingedSpaceModuleAdjunction
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

attribute [local implicit_reducible] TopCat.Sheaf TopCat.Presheaf.IsSheaf
  CategoryTheory.sheafCompose

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  {A B C : SheafOfModules.{u} (structureRingSheaf Y)}

/-- The morphism `A ⊗ B ⟶ C` of a bilinear map. -/
noncomputable def ofBilinearSheaf (β : SheafOfModules.BilinearMap A B C) :
    ((sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).obj A).obj B ⟶ C :=
  ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction ⟨Y.presheaf, Y.IsSheaf⟩).homEquiv
      (PresheafOfModules.tensorObj A.val B.val) C).symm (PresheafOfModules.ofBilinear β)

/-- The morphism of a bilinear map `β` sends `x ⊗ y` to `β x y`. -/
lemma ofBilinearSheaf_unit_tmul (β : SheafOfModules.BilinearMap A B C)
    (U : (Opens Y.carrier)ᵒᵖ) (x : A.val.obj U) (y : B.val.obj U) :
    Hom.app (ofBilinearSheaf β).val U
        (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨Y.presheaf, Y.IsSheaf⟩).unit.app
            (PresheafOfModules.tensorObj A.val B.val)) U (x ⊗ₜ y)) = β.app U x y :=
  (hom_congr_apply (DCAG.SheafOfModules.Tensor.sheafificationAdjunction_unit_comp_homEquiv_symm
    (PresheafOfModules.ofBilinear β)) U (x ⊗ₜ y)).trans
    (PresheafOfModules.ofBilinear_tmul β U x y)

/-- The morphism `f^* A ⊗ f^* B ⟶ f^* C` of a bilinear map of `A` and `B` into `C`. -/
noncomputable def pullbackBilinearHom (β : SheafOfModules.BilinearMap A B C) :
    ((sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).obj
      ((pullbackFunctor f).obj A)).obj ((pullbackFunctor f).obj B) ⟶
      (pullbackFunctor f).obj C :=
  inv (comparison f A B) (I := comparison_isIso f A B) ≫ (pullbackFunctor f).map (ofBilinearSheaf β)

/-- The inverse image of a bilinear map of `A` and `B` into `C`: a bilinear map of `f^* A` and `f^*
B` into `f^* C`. -/
noncomputable def pullbackBilinear (β : SheafOfModules.BilinearMap A B C) :
    SheafOfModules.BilinearMap ((pullbackFunctor f).obj A) ((pullbackFunctor f).obj B)
      ((pullbackFunctor f).obj C) :=
  PresheafOfModules.toBilinear (O := X.presheaf)
    ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction ⟨X.presheaf, X.IsSheaf⟩).homEquiv _ _
        (pullbackBilinearHom f β))

/-- The inverse image of `β` sends the inverse images of the sections `a` and `b` to the inverse
image of `β a b`. -/
lemma pullbackBilinear_pullbackUnit (β : SheafOfModules.BilinearMap A B C)
    (U : (Opens Y.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) :
    (pullbackBilinear f β).app ((opensMap f).op.obj U)
        (pullbackUnit f A U a) (pullbackUnit f B U b) =
      pullbackUnit f C U (β.app U a b) := by
  have := comparison_isIso f A B
  have hcomp : comparison f A B ≫ pullbackBilinearHom f β =
      (pullbackFunctor f).map (ofBilinearSheaf β) :=
    IsIso.hom_inv_id_assoc (comparison f A B) ((pullbackFunctor f).map (ofBilinearSheaf β))
  have key : ∀ t : ((pullbackFunctor f).obj (((sheafTensor.{u, u, u, u, u} ⟨Y.presheaf,
      Y.IsSheaf⟩).obj A).obj B)).val.obj
        ((opensMap f).op.obj U),
      Hom.app (pullbackBilinearHom f β).val ((opensMap f).op.obj U)
        (Hom.app (comparison f A B).val ((opensMap f).op.obj U) t) =
      Hom.app ((pullbackFunctor f).map (ofBilinearSheaf β)).val ((opensMap f).op.obj U) t :=
    fun t ↦ hom_congr_apply
      (congrArg (SheafOfModules.forget (structureRingSheaf X)).map hcomp) _ t
  have hnat := pullbackUnit_naturality (f := f) (A := ((sheafTensor.{u, u, u, u, u} ⟨Y.presheaf,
      Y.IsSheaf⟩).obj A).obj B) (A' := C)
    (ofBilinearSheaf β) U (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨Y.presheaf, Y.IsSheaf⟩).unit.app
            (PresheafOfModules.tensorObj A.val B.val)) U (a ⊗ₜ b))
  exact (congrArg
    (fun value ↦ Hom.app (pullbackBilinearHom f β).val ((opensMap f).op.obj U) value)
    (comparison_pullbackUnit_unit_tmul f A B U a b).symm).trans
      ((key _).trans
        (hnat.trans (congrArg (pullbackUnit f C U) (ofBilinearSheaf_unit_tmul β U a b))))

end DCAG.RingedSpace

end
