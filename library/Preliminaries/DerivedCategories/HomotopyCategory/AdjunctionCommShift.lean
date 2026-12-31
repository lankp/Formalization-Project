/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategory/AdjunctionCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison
public import Preliminaries.DerivedCategories.HomotopyCategory.InducedCommShift

/-!
# The adjunction on homotopy categories and the shift

An adjunction `F ⊣ G` of additive functors induces an adjunction between the functors on homotopy
categories of `ℤ`-indexed complexes. It is compatible with the shifts.

## Main results

* `CategoryTheory.Adjunction.commShift_mapHomotopyCategoryAdjunction`: the statement.
-/

@[expose] public section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

variable {A : Type u} [Category.{v} A] [Preadditive A] {B : Type u'} [Category.{v'} B]
  [Preadditive B]

/-- The isomorphism between the identity of the homotopy category and the functor that the identity
functor induces commutes with the shift. -/
instance commShift_mapHomotopyCategoryIdIso :
    NatTrans.CommShift (Functor.mapHomotopyCategoryIdIso A (ComplexShape.up ℤ)).hom ℤ := by
  refine NatTrans.commShift_of_whiskerLeft
    (HomotopyCategory.quotient A (ComplexShape.up ℤ)) _ ?_
  refine NatTrans.commShift_of_eq (θ :=
    ((𝟭 A).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom ≫
      Functor.whiskerRight (Functor.mapHomologicalComplexIdIso A (ComplexShape.up ℤ)).hom
        (HomotopyCategory.quotient A (ComplexShape.up ℤ)) ≫
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).leftUnitor.hom ≫
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).rightUnitor.inv) ?_
  ext K
  exact ((Category.id_comp (obj := HomotopyCategory A (ComplexShape.up ℤ)) _).trans
    ((congrArg (_ ≫ ·) (Category.id_comp (obj := HomotopyCategory A (ComplexShape.up ℤ)) _)).trans
      (Category.comp_id (obj := HomotopyCategory A (ComplexShape.up ℤ)) _))).symm

/-- The unit of the adjunction on homotopy categories commutes with the shift. -/
instance Adjunction.commShift_mapHomotopyCategoryAdjunction_unit {F : A ⥤ B} {G : B ⥤ A}
    [F.Additive] [G.Additive] (adj : F ⊣ G) :
    NatTrans.CommShift (adj.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).unit ℤ := by
  rw [Adjunction.mapHomotopyCategoryAdjunction_unit_eq]
  infer_instance

/-- The adjunction on homotopy categories is compatible with the shifts. -/
instance Adjunction.commShift_mapHomotopyCategoryAdjunction {F : A ⥤ B} {G : B ⥤ A} [F.Additive]
    [G.Additive] (adj : F ⊣ G) :
    (adj.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).CommShift ℤ :=
  Adjunction.CommShift.mk' _ _ inferInstance

end CategoryTheory
