/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/Compactification/CompositionChase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import Mathlib.CategoryTheory.Whiskering

/-!
# Pasting a comparison in the middle of a composite of functors

The transformation `(g ∘ f)^! ⟶ f^! ∘ g^!` of [Stacks, Tag 0ATX] rewrites the first and the last
functor of a composite by isomorphisms and applies a base change map in the middle.  This file
states that shape for arbitrary functors.

## Main definitions

* `CategoryTheory.NatTrans.pasteMiddle`: the composite `K₀ ⋙ R ⟶ B ⋙ I ⋙ Q ⋙ V`.

## Main results

* `CategoryTheory.NatTrans.isIso_whiskerLeft_pasteMiddle`: it is invertible along a functor `W` as
  soon as the transformation in the middle is invertible along `W ⋙ B`.

## References

* [Stacks Project, Tag 0ATX](https://stacks.math.columbia.edu/tag/0ATX)
-/

@[expose] public section

namespace CategoryTheory.NatTrans

variable {C₀ C₁ C₂ C₃ C₄ C₅ : Type*} [Category C₀] [Category C₁] [Category C₂] [Category C₃]
  [Category C₄] [Category C₅] {K₀ : C₀ ⥤ C₂} {B : C₀ ⥤ C₁} {P : C₁ ⥤ C₂} {R : C₂ ⥤ C₅}
  {F : C₂ ⥤ C₃} {V : C₃ ⥤ C₅} {I : C₁ ⥤ C₄} {Q : C₄ ⥤ C₃}

/-- The transformation `K₀ ⋙ R ⟶ B ⋙ I ⋙ Q ⋙ V` made of `α : K₀ ⟶ B ⋙ P` on the first functor,
`β : R ⟶ F ⋙ V` on the last and `γ : P ⋙ F ⟶ I ⋙ Q` in the middle. -/
def pasteMiddle (α : K₀ ⟶ B ⋙ P) (β : R ⟶ F ⋙ V) (γ : P ⋙ F ⟶ I ⋙ Q) :
    K₀ ⋙ R ⟶ B ⋙ I ⋙ Q ⋙ V :=
  Functor.whiskerRight α R ≫ (Functor.associator B P R).hom ≫
    Functor.whiskerLeft B (Functor.whiskerLeft P β ≫ (Functor.associator P F V).inv ≫
      Functor.whiskerRight γ V ≫ (Functor.associator I Q V).hom)

/-- The components of `CategoryTheory.NatTrans.pasteMiddle`. -/
@[simp]
theorem pasteMiddle_app (α : K₀ ⟶ B ⋙ P) (β : R ⟶ F ⋙ V) (γ : P ⋙ F ⟶ I ⋙ Q) (K : C₀) :
    (pasteMiddle α β γ).app K =
      R.map (α.app K) ≫ β.app (P.obj (B.obj K)) ≫ V.map (γ.app (B.obj K)) := by
  simp [pasteMiddle]

/-- `CategoryTheory.NatTrans.pasteMiddle` is invertible along `W` if its outer transformations are
isomorphisms and the one in the middle is invertible along `W ⋙ B`. -/
theorem isIso_whiskerLeft_pasteMiddle {C : Type*} [Category C] (W : C ⥤ C₀) (α : K₀ ≅ B ⋙ P)
    (β : R ≅ F ⋙ V) (γ : P ⋙ F ⟶ I ⋙ Q) [IsIso (Functor.whiskerLeft (W ⋙ B) γ)] :
    IsIso (Functor.whiskerLeft W (pasteMiddle α.hom β.hom γ)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  have : IsIso (γ.app (B.obj (W.obj K))) :=
    NatIso.isIso_app_of_isIso (Functor.whiskerLeft (W ⋙ B) γ) K
  simp only [Functor.whiskerLeft_app, pasteMiddle_app]
  infer_instance

end CategoryTheory.NatTrans

end
