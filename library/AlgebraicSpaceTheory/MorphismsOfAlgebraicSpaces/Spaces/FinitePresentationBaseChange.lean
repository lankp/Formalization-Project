/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category

/-!
# Quasi-separatedness and finite presentation are stable under base change

## Main definitions

* `AlgebraicGeometry.Space.quasiCompactPresheafProperty`: quasi-compactness, as a property of
  morphisms of presheaves on the big fppf site.

## Main results

* `AlgebraicGeometry.Space.isQuasiSeparated_pullback`: **Stacks 03KL**, quasi-separated morphisms.
* `AlgebraicGeometry.Space.isFinitePresentation_isStableUnderBaseChange`,
  `AlgebraicGeometry.Space.IsFinitePresentation.of_isPullback`: **Stacks 03XR**, morphisms of finite
  presentation.

## References

* [Stacks Project, Tag 03KL](https://stacks.math.columbia.edu/tag/03KL)
* [Stacks Project, Tag 03XR](https://stacks.math.columbia.edu/tag/03XR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Quasi-compactness, as a property of morphisms of presheaves on the big fppf site. -/
abbrev quasiCompactPresheafProperty :
    MorphismProperty ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  fun _ _ f ↦ IsQuasiCompact B S hS f

/-- Quasi-compact morphisms are stable under base change. -/
instance quasiCompactPresheafProperty_isStableUnderBaseChange :
    (quasiCompactPresheafProperty B S hS).IsStableUnderBaseChange where
  of_isPullback sq hg := isQuasiCompact_of_isPullback B S hS sq hg

/-- **Stacks 03KL, quasi-separated.** A base change of a quasi-separated morphism is
quasi-separated. See also [SGA, 4 VI 1.9.1]. -/
@[stacks 03KL "quasi_separated_base_change"]
theorem isQuasiSeparated_pullback {X Y Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (hf : IsQuasiSeparated B S hS f) :
    IsQuasiSeparated B S hS (pullback.snd f g) :=
  (MorphismProperty.IsStableUnderBaseChange.diagonal
    (P := quasiCompactPresheafProperty B S hS)).of_isPullback
      (IsPullback.of_hasPullback f g) hf

/-- Quasi-separated morphisms of algebraic spaces are stable under base change. -/
instance isQuasiSeparated_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsQuasiSeparated B S hS f.hom) where
  of_isPullback sq hg :=
    (MorphismProperty.IsStableUnderBaseChange.diagonal
      (P := quasiCompactPresheafProperty B S hS)).of_isPullback
        (AlgebraicSpaces.isPullback_hom B S hS sq) hg

/-- **Stacks 03XR, finite presentation.** Morphisms of finite presentation of algebraic spaces are
stable under base change. See also [SGA, 1 VIII 3.6]. -/
@[stacks 03XR "finite presentation"]
instance isFinitePresentation_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsFinitePresentation B S hS f.hom) := by
  have : MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsQuasiCompact B S hS f.hom) :=
    ⟨fun sq hg ↦ isQuasiCompact_of_isPullback B S hS
      (AlgebraicSpaces.isPullback_hom B S hS sq) hg⟩
  have := isLocallyOfFinitePresentation_isStableUnderBaseChange B S hS
  have : MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦
        IsQuasiCompact B S hS f.hom ∧ IsQuasiSeparated B S hS f.hom) :=
    MorphismProperty.IsStableUnderBaseChange.inf
      (P := fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsQuasiCompact B S hS f.hom)
      (Q := fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ IsQuasiSeparated B S hS f.hom)
  exact MorphismProperty.IsStableUnderBaseChange.inf
    (P := fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦
      IsLocallyOfFinitePresentation B S hS f.hom)
    (Q := fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦
      IsQuasiCompact B S hS f.hom ∧ IsQuasiSeparated B S hS f.hom)

/-- In a cartesian square of algebraic spaces the base change `b` of a morphism `f` of finite
presentation is of finite presentation. -/
theorem IsFinitePresentation.of_isPullback
    {W X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z)
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (hf : IsFinitePresentation B S hS f) :
    IsFinitePresentation B S hS b := by
  let P : ObjectProperty ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := IsAlgebraicSpace B S hS
  let W' : P.FullSubcategory := ⟨W, hW⟩
  let X' : P.FullSubcategory := ⟨X, hX⟩
  let Y' : P.FullSubcategory := ⟨Y, hY⟩
  let Z' : P.FullSubcategory := ⟨Z, hZ⟩
  have h' : IsPullback (ObjectProperty.homMk a : W' ⟶ X')
      (ObjectProperty.homMk b : W' ⟶ Y')
      (ObjectProperty.homMk f : X' ⟶ Z') (ObjectProperty.homMk g : Y' ⟶ Z') :=
    IsPullback.of_map P.ι (ObjectProperty.hom_ext _ h.w) h
  exact MorphismProperty.of_isPullback
    (P := fun ⦃F G : AlgebraicSpaces B S hS⦄ (k : F ⟶ G) ↦
      IsFinitePresentation B S hS k.hom) h' hf

end AlgebraicGeometry.Space

end
