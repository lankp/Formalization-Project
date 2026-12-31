/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategory/AdjunctionComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedSections.FlatPushforwardPreservesKInjectives
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints

/-!
# The unit of the adjunction on homotopy categories

An adjunction `F ⊣ G` of additive functors induces an adjunction between the functors on homotopy
categories. Its unit is that of `F ⊣ G` up to the isomorphisms for the identity and for the
composite `F ⋙ G`.

## Main definitions

* `CategoryTheory.Functor.mapHomotopyCategoryIdIso`: the identity functor induces the identity of
  the homotopy category.

## Main results

* `CategoryTheory.Adjunction.mapHomotopyCategoryAdjunction_unit_eq`: the statement on the unit.

## References

* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
-/

@[expose] public noncomputable section

namespace CategoryTheory

universe v u v' u'

variable {ι : Type*} {V : Type u} [Category.{v} V] [Preadditive V] {W : Type u'}
  [Category.{v'} W] [Preadditive W]

/-- The functor on homotopy categories that the identity functor induces is the identity. -/
def Functor.mapHomotopyCategoryIdIso (V : Type u) [Category.{v} V] [Preadditive V]
    (c : ComplexShape ι) :
    (𝟭 V).mapHomotopyCategory c ≅ 𝟭 (HomotopyCategory V c) :=
  Quotient.natIsoLift _ (Functor.isoWhiskerRight
    (Functor.mapHomologicalComplexIdIso V c) (HomotopyCategory.quotient V c))

variable {F : V ⥤ W} {G : W ⥤ V} [F.Additive] [G.Additive]

/-- The unit of the adjunction on homotopy categories that `adj : F ⊣ G` induces is that of `adj`,
up to the isomorphisms for the identity and for the composite `F ⋙ G`. -/
theorem Adjunction.mapHomotopyCategoryAdjunction_unit_eq (adj : F ⊣ G) (c : ComplexShape ι) :
    (adj.mapHomotopyCategoryAdjunction c).unit =
      (Functor.mapHomotopyCategoryIdIso V c).inv ≫
        NatTrans.mapHomotopyCategory adj.unit c ≫
        (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) c).inv := by
  ext ⟨K⟩
  have h : (CategoryTheory.Adjunction.mapHomologicalComplexAdjunction adj c).unit.app K =
      (Functor.mapHomologicalComplexIdIso V c).inv.app K ≫
        (NatTrans.mapHomologicalComplex adj.unit c).app K ≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).inv.app K := by
    ext i
    simp [mapHomologicalComplexAdjunction_unit_app_f]
  exact (congrArg (HomotopyCategory.quotient V c).map h).trans
    (((HomotopyCategory.quotient V c).map_comp _ _).trans
      (congrArg (_ ≫ ·) ((HomotopyCategory.quotient V c).map_comp _ _)))

end CategoryTheory

end
