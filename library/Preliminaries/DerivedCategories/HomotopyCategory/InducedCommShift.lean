/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategory/InducedCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Shift.DetectingCommShift
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow

/-!
# Transformations on homotopy categories and the shift

An additive functor between preadditive categories induces functors on the homotopy category and on
the bounded below homotopy category, and these commute with the shift. So do the transformations
that a transformation of additive functors induces, and the isomorphisms for composites.

## Main results

* `CategoryTheory.commShift_mapHomotopyCategory`: transformations on homotopy categories commute
  with the shift.
* `CategoryTheory.commShift_mapHomotopyCategoryCompIso` and
  `CategoryTheory.commShift_mapHomotopyCategoryPlusCompIso`: the isomorphisms `F_* ⋙ G_* ≅ H_*` that
  an isomorphism `F ⋙ G ≅ H` induces on homotopy categories and on bounded below ones commute with
  the shift.
-/

@[expose] public section

universe v u v' u' v'' u''

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

variable {A : Type u} [Category.{v} A] [Preadditive A] {B : Type u'} [Category.{v'} B]
  [Preadditive B] {E : Type u''} [Category.{v''} E] [Preadditive E]

/-- The transformation on homotopy categories that a transformation of additive functors induces
commutes with the shift. -/
instance commShift_mapHomotopyCategory {F G : A ⥤ B} [F.Additive] [G.Additive] (α : F ⟶ G) :
    NatTrans.CommShift (NatTrans.mapHomotopyCategory α (ComplexShape.up ℤ)) ℤ := by
  refine NatTrans.commShift_of_whiskerLeft
    (HomotopyCategory.quotient A (ComplexShape.up ℤ)) _ ?_
  refine NatTrans.commShift_of_eq_conj (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ))
    (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ))
    (Functor.whiskerRight (α.mapHomologicalComplex (ComplexShape.up ℤ))
      (HomotopyCategory.quotient B (ComplexShape.up ℤ))) ?_
  ext K
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The isomorphism `F_* ⋙ G_* ≅ H_*` on homotopy categories that `e : F ⋙ G ≅ H` induces commutes
with the shift. -/
instance commShift_mapHomotopyCategoryCompIso {F : A ⥤ B} {G : B ⥤ E} {H : A ⥤ E}
    (e : F ⋙ G ≅ H) [F.Additive] [G.Additive] [H.Additive] :
    NatTrans.CommShift (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)).hom ℤ := by
  refine NatTrans.commShift_of_whiskerLeft
    (HomotopyCategory.quotient A (ComplexShape.up ℤ)) _ ?_
  refine NatTrans.commShift_of_eq (θ :=
    (Functor.associator (HomotopyCategory.quotient A (ComplexShape.up ℤ))
        (F.mapHomotopyCategory (ComplexShape.up ℤ))
        (G.mapHomotopyCategory (ComplexShape.up ℤ))).inv ≫
      Functor.whiskerRight (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom
        (G.mapHomotopyCategory (ComplexShape.up ℤ)) ≫
      (Functor.associator (F.mapHomologicalComplex (ComplexShape.up ℤ))
        (HomotopyCategory.quotient B (ComplexShape.up ℤ))
        (G.mapHomotopyCategory (ComplexShape.up ℤ))).hom ≫
      Functor.whiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
        (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom ≫
      (Functor.associator (F.mapHomologicalComplex (ComplexShape.up ℤ))
        (G.mapHomologicalComplex (ComplexShape.up ℤ))
        (HomotopyCategory.quotient E (ComplexShape.up ℤ))).inv ≫
      Functor.whiskerRight (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).hom
        (HomotopyCategory.quotient E (ComplexShape.up ℤ)) ≫
      (H.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv) ?_
  ext K
  exact ((Category.id_comp _).trans
    ((((G.mapHomotopyCategory (ComplexShape.up ℤ)).map_id _) =≫ _).trans
      ((Category.id_comp _).trans ((Category.id_comp _).trans ((Category.id_comp _).trans
        ((Category.id_comp _).trans (Category.comp_id _))))))).symm

/-- The isomorphism `F_* ⋙ G_* ≅ H_*` on bounded below homotopy categories that `e : F ⋙ G ≅ H`
induces commutes with the shift. -/
instance commShift_mapHomotopyCategoryPlusCompIso {F : A ⥤ B} {G : B ⥤ E} {H : A ⥤ E}
    (e : F ⋙ G ≅ H) [F.Additive] [G.Additive] [H.Additive] :
    NatTrans.CommShift (Functor.mapHomotopyCategoryPlusCompIso e).hom ℤ := by
  refine NatTrans.CommShift.of_comp_faithful (G := HomotopyCategory.Plus.ι E) ?_
  let eF : F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι B ≅
      HomotopyCategory.Plus.ι A ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) :=
    ObjectProperty.liftCompιIso ..
  let eG : G.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι E ≅
      HomotopyCategory.Plus.ι B ⋙ G.mapHomotopyCategory (ComplexShape.up ℤ) :=
    ObjectProperty.liftCompιIso ..
  let eH : H.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι E ≅
      HomotopyCategory.Plus.ι A ⋙ H.mapHomotopyCategory (ComplexShape.up ℤ) :=
    ObjectProperty.liftCompιIso ..
  have : NatTrans.CommShift eF.hom ℤ := Functor.CommShift.ofComp_compatibility _ _
  have : NatTrans.CommShift eG.hom ℤ := Functor.CommShift.ofComp_compatibility _ _
  have : NatTrans.CommShift eH.hom ℤ := Functor.CommShift.ofComp_compatibility _ _
  refine NatTrans.commShift_of_eq (θ :=
    (Functor.associator F.mapHomotopyCategoryPlus G.mapHomotopyCategoryPlus
        (HomotopyCategory.Plus.ι E)).hom ≫
      Functor.whiskerLeft F.mapHomotopyCategoryPlus eG.hom ≫
      (Functor.associator F.mapHomotopyCategoryPlus (HomotopyCategory.Plus.ι B)
        (G.mapHomotopyCategory (ComplexShape.up ℤ))).inv ≫
      Functor.whiskerRight eF.hom (G.mapHomotopyCategory (ComplexShape.up ℤ)) ≫
      (Functor.associator (HomotopyCategory.Plus.ι A)
        (F.mapHomotopyCategory (ComplexShape.up ℤ))
        (G.mapHomotopyCategory (ComplexShape.up ℤ))).hom ≫
      Functor.whiskerLeft (HomotopyCategory.Plus.ι A)
        (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)).hom ≫
      eH.inv) ?_
  ext K
  exact ((Category.id_comp _).trans ((Category.id_comp _).trans ((Category.id_comp _).trans
    ((((G.mapHomotopyCategory (ComplexShape.up ℤ)).map_id _) =≫ _).trans
      ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _))))))).symm

end CategoryTheory

end
