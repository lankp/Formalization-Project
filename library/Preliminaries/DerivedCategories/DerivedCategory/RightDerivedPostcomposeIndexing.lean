/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedPostcomposeIndexing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorExtendHomotopyHomology
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Composite

/-!
# The right derived functors of a composition with an exact functor, on objects

## Main results

* `DCAG.DerivedIndexing.rightDerivedCompIso_hom_app`: the isomorphism `Rⁿ(F ⋙ G) ≅ Rⁿ F ⋙ G` of
  `CategoryTheory.Functor.rightDerivedCompIso` at an object is the isomorphism `Hⁿ(G(K)) ≅ G(Hⁿ(K))`
  for `K` the image under `F` of the chosen injective resolution.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits ComplexShape

namespace DCAG.DerivedIndexing

universe v v' v'' u u' u''

variable {C : Type u} {D : Type u'} {D' : Type u''}
  [Category.{v} C] [Category.{v'} D] [Category.{v''} D']
  [Abelian C] [Abelian D] [Abelian D'] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ D') [G.Additive] [G.PreservesHomology]

/-- The isomorphism `Rⁿ(F ⋙ G)(X) ≅ G(Rⁿ F (X))` is the isomorphism `Hⁿ(G(K)) ≅ G(Hⁿ(K))` for `K =
F(I)`, with `I` the chosen injective resolution of `X`. -/
lemma rightDerivedCompIso_hom_app (n : ℕ) (X : C) :
    (F.rightDerivedCompIso G n).hom.app X =
      (G.mapHomotopyCategoryHomologyIso (ComplexShape.up ℕ) n).hom.app
        ((F.mapHomotopyCategory (ComplexShape.up ℕ)).obj ((injectiveResolutions C).obj X)) := by
  have h0 : (F.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℕ)).inv.app
      ((injectiveResolutions C).obj X) = 𝟙 _ := rfl
  have h1 : (HomotopyCategory.homologyFunctor D' (ComplexShape.up ℕ) n).map
        ((F.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℕ)).inv.app
          ((injectiveResolutions C).obj X)) = 𝟙 _ :=
    (congrArg (HomotopyCategory.homologyFunctor D' (ComplexShape.up ℕ) n).map h0).trans
      ((HomotopyCategory.homologyFunctor D' (ComplexShape.up ℕ) n).map_id _)
  exact (congrArg (fun w ↦ w ≫
      (G.mapHomotopyCategoryHomologyIso (ComplexShape.up ℕ) n).hom.app
        ((F.mapHomotopyCategory (ComplexShape.up ℕ)).obj
          ((injectiveResolutions C).obj X))) h1).trans (Category.id_comp _)

end DCAG.DerivedIndexing

end
