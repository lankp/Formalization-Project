/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/InternalHomAndFlatness/SheafTensorHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf
public import Preliminaries.ModulesOnSites.Presheaf.TensorHomAdjunction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPreservesColimits
import Preliminaries.Tags.StacksAttribute

/-!
# The adjunction of tensor product and internal Hom

## References

* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite

namespace DCAG.PresheafOfModules.InternalHom

universe v u

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{max u v})
variable (F G H : _root_.PresheafOfModules.{max u v} (ringPresheaf O))

/-- The morphism `F ⟶ Hom(G, H)` of `b : F ⊗ G ⟶ H` sends `x` over `U` to `y ↦ b(x|_V ⊗ y)`. -/
theorem presheafTensorHomEquiv_section_apply (b : F ⊗ G ⟶ H) (U : C) (x : F.obj (op U))
    (V : (Over U)ᵒᵖ) (y : ((restrFun O U).obj G).obj V) :
    ((((presheafTensorHomEquiv O F G H b).app (op U)).hom x).app V).hom y =
      (b.app (op V.unop.left)).hom
        ((ConcreteCategory.hom (F.map V.unop.hom.op)) x ⊗ₜ[O.obj (op V.unop.left)] y) :=
  rfl

end DCAG.PresheafOfModules.InternalHom

namespace DCAG.SheafOfModules.InternalHom

open DCAG.PresheafOfModules.InternalHom (presheafTensorHomEquiv
  presheafTensorHomEquiv_section_apply)

universe v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})

/-- The internal Hom of two sheaves of modules. -/
noncomputable def siteSheafInternalHom
    (G H : _root_.SheafOfModules.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :
    _root_.SheafOfModules.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O) :=
  ⟨internalHom O.obj G.val H.val, internalHom_isSheaf O.obj G.val H.val H.isSheaf⟩

/-- Morphisms `F ⊗ G ⟶ H` are morphisms `F ⟶ Hom(G, H)`. -/
noncomputable def sheafTensorHomEquivPlain
    (F G H :
      _root_.SheafOfModules.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor (J := J) (O)).obj F).obj G ⟶ H) ≃
      (F ⟶ siteSheafInternalHom J O G H) :=
  ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).homEquiv _ _).trans
    ((presheafTensorHomEquiv O.obj F.val G.val H.val).trans
      { toFun := fun f ↦ ⟨f⟩
        invFun := fun f ↦ f.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })

omit [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})] in
/-- The morphism `F ⟶ Hom(G, H)` of `b : F ⊗ G ⟶ H` sends `x` to `y ↦ b(x ⊗ y)`. -/
theorem sheafTensorHomEquivPlain_apply
    (F G H : _root_.SheafOfModules.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) O))
    (b : ((DCAG.SheafOfModules.Tensor.sheafTensor (J := J) (O)).obj F).obj G ⟶ H)
    (U : C) (x : F.val.obj (op U)) (y : G.val.obj (op U)) :
    (((sheafTensorHomEquivPlain J O F G H b).val.app (op U) x).app
      (op (Over.mk (𝟙 U)))).hom y =
    b.val.app (op U)
        (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).unit.app
            (F.val ⊗ G.val)).app (op U)
              (x ⊗ₜ[O.obj.obj (op U)] y)) := by
  have hid : (ConcreteCategory.hom (F.val.map (𝟙 U).op)) x = x :=
    congrArg (fun φ ↦ (ConcreteCategory.hom φ) x) (F.val.map_id (op U))
  let e := (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).homEquiv _ _ b
  exact (presheafTensorHomEquiv_section_apply O.obj F.val G.val H.val e U x
    (op (Over.mk (𝟙 U))) y).trans <|
    (congrArg (fun t ↦ ConcreteCategory.hom (e.app (op U)) (t ⊗ₜ[O.obj.obj (op U)] y)) hid).trans
      (congrArg (fun φ : F.val ⊗ G.val ⟶ H.val ↦
          ConcreteCategory.hom (φ.app (op U)) (x ⊗ₜ[O.obj.obj (op U)] y))
        ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).homEquiv_unit _ _ b))

end DCAG.SheafOfModules.InternalHom
