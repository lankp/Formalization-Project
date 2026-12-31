/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalStrictColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness

/-!
# The two monoidal structures on sheaves of modules agree on morphisms

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory GradedObject

noncomputable section

universe v u

namespace DCAG.SheafOfModules.Strict

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  (R : Sheaf J CommRingCat.{max u v})

/-- Sheaves of modules over a sheaf of commutative rings. -/
abbrev Mod := SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)

omit [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}] in
/-- The presheaf of rings of a sheaf of commutative rings is a sheaf. -/
theorem isSheaf_ringSheaf : Presheaf.IsSheaf J
    (ringPresheaf R.obj) :=
  (DCAG.SheafOfModules.Tensor.ringSheaf R).property

/-- The morphism `D ⊗ g` of the strict monoidal structure is that of the tensor product of sheaves.
-/
theorem whiskerLeft_eq_sheafTensor (D : Mod R) {A B : Mod R} (g : A ⟶ B) :
    MonoidalCategoryStruct.whiskerLeft
        (self := (monoidalCategory R.obj (isSheaf_ringSheaf R)).toMonoidalCategoryStruct) D g =
      ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj D).map g :=
  (congrArg
      (fun φ ↦ (tensorObjIso R.obj (isSheaf_ringSheaf R) D A).inv ≫ φ ≫
        (tensorObjIso R.obj (isSheaf_ringSheaf R) D B).hom)
      (@MonoidalCategory.id_tensorHom _ _
        (DCAG.SheafOfModules.monoidalCategory R.obj (isSheaf_ringSheaf R)) D _ _ g).symm).trans
    ((tensorHom_eq_sheafifyMap R.obj (isSheaf_ringSheaf R) (𝟙 D) g).trans
      (DCAG.SheafOfModules.Tensor.sheafTensor_obj_map R D g).symm)

/-- The morphism `g ⊗ D` of the strict monoidal structure is that of the tensor product of sheaves.
-/
theorem whiskerRight_eq_sheafTensor {A B : Mod R} (g : A ⟶ B) (D : Mod R) :
    MonoidalCategoryStruct.whiskerRight
        (self := (monoidalCategory R.obj (isSheaf_ringSheaf R)).toMonoidalCategoryStruct) g D =
      ((DCAG.SheafOfModules.Tensor.sheafTensor R).map g).app D :=
  (congrArg
      (fun φ ↦ (tensorObjIso R.obj (isSheaf_ringSheaf R) A D).inv ≫ φ ≫
        (tensorObjIso R.obj (isSheaf_ringSheaf R) B D).hom)
      (@MonoidalCategory.tensorHom_id _ _
        (DCAG.SheafOfModules.monoidalCategory R.obj (isSheaf_ringSheaf R)) _ _ g D).symm).trans
    ((tensorHom_eq_sheafifyMap R.obj (isSheaf_ringSheaf R) g (𝟙 D)).trans
      (DCAG.SheafOfModules.Tensor.sheafTensor_map_app R g D).symm)

end DCAG.SheafOfModules.Strict
