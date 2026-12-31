/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsiteSheafTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteSheafification

/-!
# Tensor products of modules and restriction to a dense subsite
-/

@[expose] public section

open CategoryTheory

universe w v₁ u₁ v₂ u₂

namespace DCAG.DenseSubsiteModules

section DenseSubsite

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  (J : GrothendieckTopology C) (K : GrothendieckTopology C')
  (v : C ⥤ C') [v.IsDenseSubsite J K]
  [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The presheaf of a restriction is the restriction of the presheaf. -/
theorem forget_comp_presheafCommRingRestrict (O : Sheaf K CommRingCat.{w}) :
    SheafOfModules.forget.{w} (DCAG.commRingSheafToRingSheaf O) ⋙
        presheafCommRingRestrict J K v O =
      moduleRestriction.{w} J K v (DCAG.commRingSheafToRingSheaf O) ⋙
        SheafOfModules.forget.{w}
          (DCAG.commRingSheafToRingSheaf (commRingRestriction J K v O)) := rfl

/-- The tensor product of presheaves commutes with restriction. -/
theorem tensorRight_comp_presheafCommRingRestrict (O : Sheaf K CommRingCat.{w})
    (N : SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) :
    DCAG.presheafTensorRight (O := O.obj) N.val ⋙ presheafCommRingRestrict J K v O =
      presheafCommRingRestrict J K v O ⋙
        DCAG.presheafTensorRight (O := (commRingRestriction J K v O).obj)
          ((presheafCommRingRestrict J K v O).obj N.val) := rfl

/-- The restriction of the presheaf of `N` is the presheaf of its restriction. -/
theorem presheafCommRingRestrict_obj_val (O : Sheaf K CommRingCat.{w})
    (N : SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) :
    (presheafCommRingRestrict J K v O).obj N.val =
      ((moduleRestriction.{w} J K v (DCAG.commRingSheafToRingSheaf O)).obj N).val := rfl

/-- The tensor product with `N` commutes with restriction, on presheaves. -/
theorem forget_tensorRight_comp_presheafCommRingRestrict (O : Sheaf K CommRingCat.{w})
    (N : SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) :
    (SheafOfModules.forget.{w} (DCAG.commRingSheafToRingSheaf O) ⋙
        DCAG.presheafTensorRight (O := O.obj) N.val) ⋙ presheafCommRingRestrict J K v O =
      (moduleRestriction.{w} J K v (DCAG.commRingSheafToRingSheaf O) ⋙
          SheafOfModules.forget.{w}
            (DCAG.commRingSheafToRingSheaf (commRingRestriction J K v O))) ⋙
        DCAG.presheafTensorRight (O := (commRingRestriction J K v O).obj)
          ((moduleRestriction.{w} J K v (DCAG.commRingSheafToRingSheaf O)).obj N).val := by
  rw [← presheafCommRingRestrict_obj_val, ← forget_comp_presheafCommRingRestrict]
  exact congrArg (fun F ↦ SheafOfModules.forget.{w} (DCAG.commRingSheafToRingSheaf O) ⋙ F)
    (tensorRight_comp_presheafCommRingRestrict J K v O N)

variable [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The tensor product with `N` followed by restriction, as a composition of functors. -/
theorem sheafTensorRight_comp_moduleRestriction_eq (O : Sheaf K CommRingCat.{w})
    (N : SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u₂, v₂, w, w, w} O).flip.obj N ⋙
        moduleRestriction.{w} J K v (DCAG.SheafOfModules.Tensor.ringSheaf O) =
      (SheafOfModules.forget.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
        (show PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj ⥤
            PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj from
          (PresheafOfModules.tensorBifunctor.{v₂, u₂, w, w, w} O.obj).flip.obj N.val)) ⋙
        (DCAG.SheafOfModules.Tensor.sheafification.{u₂, v₂, w, w} O ⋙
          moduleRestriction.{w} J K v (DCAG.SheafOfModules.Tensor.ringSheaf O)) := rfl

variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

omit [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- Restriction followed by the tensor product with `N`, as a composition of functors. -/
theorem moduleRestriction_comp_sheafTensorRight_eq
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (O : Sheaf K CommRingCat.{w})
    (N : SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) :
    ((moduleRestriction.{w} J K v (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
        SheafOfModules.forget.{w}
          (DCAG.SheafOfModules.Tensor.ringSheaf (commRingRestriction J K v O))) ⋙
      (show PresheafOfModules.{w}
            (DCAG.SheafOfModules.Tensor.ringSheaf (commRingRestriction J K v O)).obj ⥤
          PresheafOfModules.{w}
            (DCAG.SheafOfModules.Tensor.ringSheaf (commRingRestriction J K v O)).obj from
        (PresheafOfModules.tensorBifunctor.{v₁, u₁, w, w, w}
          (commRingRestriction J K v O).obj).flip.obj
            ((moduleRestriction.{w} J K v (DCAG.SheafOfModules.Tensor.ringSheaf O)).obj N).val)) ⋙
      DCAG.SheafOfModules.Tensor.sheafification.{u₁, v₁, w, w} (commRingRestriction J K v O) =
      moduleRestriction.{w} J K v (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w, w, w}
          (commRingRestriction J K v O)).flip.obj
            ((moduleRestriction.{w} J K v (DCAG.SheafOfModules.Tensor.ringSheaf O)).obj N) := rfl

/-- Sheafification commutes with restriction to a dense subsite. -/
noncomputable def commRingRestrictionTensorSheafification (O : Sheaf K CommRingCat.{w}) :
    presheafCommRingRestrict J K v O ⋙
        DCAG.SheafOfModules.Tensor.sheafification.{u₁, v₁, w, w}
          (commRingRestriction J K v O) ≅
      DCAG.SheafOfModules.Tensor.sheafification.{u₂, v₂, w, w} O ⋙
        moduleRestriction.{w} J K v (DCAG.commRingSheafToRingSheaf O) :=
  Functor.isoWhiskerLeft _
      (DCAG.SheafOfModules.Tensor.sheafificationIso (commRingRestriction J K v O)).symm ≪≫
    commRingRestrictionSheafification J K v O ≪≫
    Functor.isoWhiskerRight (DCAG.SheafOfModules.Tensor.sheafificationIso O) _

omit [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The tensor product with `N` commutes with restriction, before sheafification. -/
theorem forget_tensorRight_comp_presheafCommRingRestrict_sheafification
    (O : Sheaf K CommRingCat.{w})
    (N : SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) :
    (SheafOfModules.forget.{w} (DCAG.commRingSheafToRingSheaf O) ⋙
        DCAG.presheafTensorRight (O := O.obj) N.val) ⋙
        (presheafCommRingRestrict J K v O ⋙
          DCAG.SheafOfModules.Tensor.sheafification.{u₁, v₁, w, w}
            (commRingRestriction J K v O)) =
      moduleRestriction.{w} J K v (DCAG.commRingSheafToRingSheaf O) ⋙
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w, w, w}
            (commRingRestriction J K v O)).flip.obj
          ((moduleRestriction.{w} J K v (DCAG.commRingSheafToRingSheaf O)).obj N)) :=
  (congrArg (fun F ↦ F ⋙ DCAG.SheafOfModules.Tensor.sheafification.{u₁, v₁, w, w}
      (commRingRestriction J K v O))
    (forget_tensorRight_comp_presheafCommRingRestrict J K v O N)).trans
    (moduleRestriction_comp_sheafTensorRight_eq J K v O N)

/-- The tensor product with `N` commutes with restriction to a dense subsite. -/
noncomputable def moduleRestrictionSheafTensorRight (O : Sheaf K CommRingCat.{w})
    (N : SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u₂, v₂, w, w, w} O).flip.obj N) ⋙
        moduleRestriction.{w} J K v (DCAG.commRingSheafToRingSheaf O) ≅
      moduleRestriction.{w} J K v (DCAG.commRingSheafToRingSheaf O) ⋙
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w, w, w}
            (commRingRestriction J K v O)).flip.obj
          ((moduleRestriction.{w} J K v (DCAG.commRingSheafToRingSheaf O)).obj N)) :=
  eqToIso (sheafTensorRight_comp_moduleRestriction_eq J K v O N) ≪≫
    Functor.isoWhiskerLeft
      (SheafOfModules.forget.{w} (DCAG.commRingSheafToRingSheaf O) ⋙
        DCAG.presheafTensorRight (O := O.obj) N.val)
      (commRingRestrictionTensorSheafification J K v O).symm ≪≫
    eqToIso (forget_tensorRight_comp_presheafCommRingRestrict_sheafification J K v O N)

end DenseSubsite

end DCAG.DenseSubsiteModules
