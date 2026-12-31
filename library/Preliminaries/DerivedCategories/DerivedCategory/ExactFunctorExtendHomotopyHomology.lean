/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/ExactFunctorExtendHomotopyHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorExtendHomology

/-!
# An exact functor and homology on the homotopy category, on complexes

## Main results

* `DCAG.DerivedIndexing.mapHomotopyCategoryHomologyIso_hom_app_quotient`: for an exact functor `G`,
  the isomorphism `Hⁱ(G(K)) ≅ G(Hⁱ(K))` of `CategoryTheory.Functor.mapHomotopyCategoryHomologyIso`
  is the one for complexes.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits HomologicalComplex

namespace DCAG.DerivedIndexing

universe v v' u u'

variable {B : Type u} {D : Type u'} [Category.{v} B] [Category.{v'} D] [Abelian B] [Abelian D]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (G : B ⥤ D) [G.Additive] [G.PreservesHomology]

/-- A functor carries a morphism equal to the identity to the identity. -/
private lemma map_comp_eq_of_eq_id {C E : Type*} [Category* C] [Category* E] (F : C ⥤ E) {X : C}
    (f : X ⟶ X) (hf : f = 𝟙 X) {W : E} (w : F.obj X ⟶ W) : F.map f ≫ w = w := by
  simp [hf]

/-- On the homotopy class of a complex, `CategoryTheory.Functor.mapHomotopyCategoryHomologyIso` is
`mapExactHomologyIso`. -/
lemma mapHomotopyCategoryHomologyIso_hom_app_quotient (M : HomologicalComplex B c) (i : ι) :
    (G.mapHomotopyCategoryHomologyIso c i).hom.app ((HomotopyCategory.quotient B c).obj M) =
      (HomotopyCategory.homologyFunctorFactors D c i).hom.app
          ((G.mapHomologicalComplex c).obj M) ≫
        (mapExactHomologyIso G M i).hom ≫
          G.map ((HomotopyCategory.homologyFunctorFactors B c i).inv.app M) := by
  exact map_comp_eq_of_eq_id (HomotopyCategory.homologyFunctor D c i)
    ((G.mapHomotopyCategoryFactors c).hom.app M) rfl
    ((HomotopyCategory.homologyFunctorFactors D c i).hom.app
        ((G.mapHomologicalComplex c).obj M) ≫
      (mapExactHomologyIso G M i).hom ≫
        G.map ((HomotopyCategory.homologyFunctorFactors B c i).inv.app M))

end DCAG.DerivedIndexing

end
