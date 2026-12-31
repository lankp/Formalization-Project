/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; split into modules; names.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import Mathlib.CategoryTheory.Sites.SheafHom

/-!
# Base change of morphisms of finite presentation

## Main results

* `AlgebraicGeometry.Space.isFinitePresentation_of_isPullback`: a base change of a morphism of
  finite presentation is of finite presentation.

## References

* [Stacks Project, Tag 03XQ](https://stacks.math.columbia.edu/tag/03XQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A base change of a morphism of finite presentation is of finite presentation. -/
theorem isFinitePresentation_of_isPullback
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {W X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W)
    (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z)
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (hf : IsFinitePresentation B S hS f) :
    IsFinitePresentation B S hS b := by
  let P : ObjectProperty ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
    IsAlgebraicSpace B S hS
  let W' : P.FullSubcategory := ⟨W, hW⟩
  let X' : P.FullSubcategory := ⟨X, hX⟩
  let Y' : P.FullSubcategory := ⟨Y, hY⟩
  let Z' : P.FullSubcategory := ⟨Z, hZ⟩
  have h' : IsPullback (ObjectProperty.homMk a : W' ⟶ X')
      (ObjectProperty.homMk b : W' ⟶ Y')
      (ObjectProperty.homMk f : X' ⟶ Z') (ObjectProperty.homMk g : Y' ⟶ Z') := by
    apply IsPullback.of_map P.ι
    · exact ObjectProperty.hom_ext _ h.w
    · exact h
  exact MorphismProperty.of_isPullback
    (P := fun {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) ↦
      IsFinitePresentation B S hS f.hom) h' hf

end AlgebraicGeometry.Space
