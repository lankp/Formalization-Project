/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LeftDualSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrict
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.Tags.StacksAttribute

/-!
# The tensor product of sheaves of modules as a strict monoidal product

In the strict monoidal structure `DCAG.SheafOfModules.Strict.monoidalCategory` on sheaves of
`𝒪`-modules, whose tensor product is the tensor product sheaf and whose unit is
`SheafOfModules.unit`, the tensor product of two morphisms is the sheafification of the
objectwise tensor product of their underlying morphisms of presheaves of modules.

The objectwise tensor products `PresheafOfModules.tensorObj`,
`PresheafOfModules.Monoidal.tensorObj` and
`DCAG.SheafOfModules.TensorSheafification.tensorPresheaf` are definitionally equal once the
module universes equal the ring universe, by structure eta and proof irrelevance.

## Main results

* `DCAG.SheafOfModules.comp_sheafifyValIso_inv`: naturality of the identification of a sheaf
  of modules with its sheafification.
* `DCAG.SheafOfModules.sheafifyTensorIso_naturality`: the comparison isomorphism
  `𝒫^# ⊗ 𝒬^# ≅ (𝒫 ⊗ 𝒬)^#` is natural in both variables.
* `DCAG.SheafOfModules.Strict.tensorHom_eq_sheafifyMap`: the tensor product of two morphisms
  in the strict monoidal structure is the sheafification of the objectwise tensor product.

## Implementation notes

The tensor product sheaf `DCAG.SheafOfModules.Tensor.sheafTensor` sheafifies through the sealed
`DCAG.SheafOfModules.Tensor.sheafification`, whereas the localized monoidal structure is built
from Mathlib's sheafification `DCAG.SheafOfModules.sheafifyFunctor`. The two functors are
compared by the sealed isomorphism `DCAG.SheafOfModules.Tensor.sheafificationIso`, through which
`DCAG.SheafOfModules.tensorObjIso` lands in the tensor product sheaf, so the statements that
compare with the tensor product sheaf are made with the sealed functor.

## References

* [The Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [The Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [The Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u w

namespace DCAG

namespace SheafOfModules

attribute [local implicit_reducible] TensorSheafification.structureSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

section Counit

variable {A A' : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
  h𝒪)}

/-- Naturality of the identification `sheafifyValIso` of a sheaf of modules with its
sheafification. -/
theorem sheafifyFunctor_map_comp_sheafifyValIso_hom (f : A ⟶ A') :
    (sheafifyFunctor 𝒪 h𝒪).map f.val ≫ (sheafifyValIso 𝒪 h𝒪 A').hom =
      (sheafifyValIso 𝒪 h𝒪 A).hom ≫ f :=
  (DCAG.SheafOfModules.TensorSheafification.sheafifyAdjunction 𝒪 h𝒪).counit.naturality f

/-- Naturality of the identification `sheafifyValIso` of a sheaf of modules with its
sheafification, stated with its inverse. -/
theorem comp_sheafifyValIso_inv (f : A ⟶ A') :
    f ≫ (sheafifyValIso 𝒪 h𝒪 A').inv =
      (sheafifyValIso 𝒪 h𝒪 A).inv ≫ (sheafifyFunctor 𝒪 h𝒪).map f.val := by
  rw [Iso.comp_inv_eq, Category.assoc,
    sheafifyFunctor_map_comp_sheafifyValIso_hom 𝒪 h𝒪 f, Iso.inv_hom_id_assoc]

end Counit

section Tensorator

attribute [local instance] DCAG.SheafOfModules.monoidalCategory

variable {P P' Q Q' : PresheafOfModules.{w}
  (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf 𝒪)}

/-- The comparison isomorphism `sheafifyTensorIso` of the sheafification of a tensor product with
the tensor product of sheafifications is natural in both variables. -/
theorem sheafifyTensorIso_naturality (φ : P ⟶ P') (ψ : Q ⟶ Q') :
    ((sheafifyFunctor 𝒪 h𝒪).map φ ⊗ₘ (sheafifyFunctor 𝒪 h𝒪).map ψ) ≫
        (sheafifyTensorIso 𝒪 h𝒪 P' Q').hom =
      (sheafifyTensorIso 𝒪 h𝒪 P Q).hom ≫ (sheafifyFunctor 𝒪 h𝒪).map (φ ⊗ₘ ψ) :=
  Functor.LaxMonoidal.μ_natural (CategoryTheory.Localization.Monoidal.toMonoidalCategory
    (sheafifyFunctor 𝒪 h𝒪) (localIso (J := J) 𝒪) (sheafifyUnitIso 𝒪 h𝒪)) φ ψ

variable {A A' B B' : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
  𝒪 h𝒪)}

/-- Naturality of the identification `tensorObjIso` of the monoidal product of sheaves of
modules with the tensor product sheaf, the sealed sheafification
`DCAG.SheafOfModules.Tensor.sheafification` of the objectwise tensor product. -/
theorem tensorHom_comp_tensorObjIso (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g) ≫ (tensorObjIso 𝒪 h𝒪 A' B').hom =
      (tensorObjIso 𝒪 h𝒪 A B).hom ≫
        (DCAG.SheafOfModules.Tensor.sheafification
          ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).map
            (f.val ⊗ₘ g.val) := by
  rw [tensorObjIso_def, tensorObjIso_def]
  exact (CommSq.vert_comp
    ⟨(tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ (· ⊗ₘ ·) (comp_sheafifyValIso_inv 𝒪 h𝒪 f) (comp_sheafifyValIso_inv 𝒪 h𝒪 g)).trans
        (tensorHom_comp_tensorHom _ _ _ _).symm)⟩
    (CommSq.vert_comp ⟨sheafifyTensorIso_naturality 𝒪 h𝒪 f.val g.val⟩
      ⟨(DCAG.SheafOfModules.Tensor.sheafificationIso
        ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).hom.naturality
          _⟩)).w

end Tensorator

namespace Strict

variable {A A' B B' : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
  𝒪 h𝒪)}

/-- In the strict monoidal structure, the tensor product of two morphisms is the sheafification
`DCAG.SheafOfModules.Tensor.sheafification` of the objectwise tensor product of their underlying
morphisms of presheaves of modules. -/
theorem tensorHom_eq_sheafifyMap (f : A ⟶ A') (g : B ⟶ B') :
    MonoidalCategoryStruct.tensorHom (self := monoidalCategoryStruct 𝒪 h𝒪) f g =
      (DCAG.SheafOfModules.Tensor.sheafification
        ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).map
          (f.val ⊗ₘ g.val) :=
  (tensorHom_eq 𝒪 h𝒪 f g).trans
    ((Iso.inv_comp_eq _).2 (tensorHom_comp_tensorObjIso 𝒪 h𝒪 f g))

end Strict

end SheafOfModules

end DCAG

end
