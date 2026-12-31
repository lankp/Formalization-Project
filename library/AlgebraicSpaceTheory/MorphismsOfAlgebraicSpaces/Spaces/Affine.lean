/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Preliminaries.Categories.Pullback
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite

/-!
# Affine algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.IsAffineSpace`: a presheaf represented by an affine scheme of the site.

## Main results

* `AlgebraicGeometry.Space.IsFinite.isAffineHom`: finite morphisms are affine.
* `AlgebraicGeometry.Space.IsAffineHom.isAffineSpace_source`: the source of an affine morphism with
  affine target is affine.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A presheaf on the big fppf site is an *affine* algebraic space if it is represented by an object
whose underlying scheme is affine. -/
abbrev IsAffineSpace (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ T : BigFppfOver B S hS,
    IsAffine ((BigFppfOver.toScheme B S hS).obj T) ∧ Nonempty (F ≅ yoneda.obj T)

/-- The presheaf represented by an affine scheme is affine. -/
theorem isAffineSpace_yoneda (T : BigFppfOver B S hS)
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T)) :
    IsAffineSpace B S hS (yoneda.obj T) :=
  ⟨T, hT, ⟨Iso.refl _⟩⟩

variable {B S hS}

/-- A presheaf isomorphic to an affine algebraic space is affine. -/
theorem IsAffineSpace.of_iso {F F' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (h : IsAffineSpace B S hS F) (e : F ≅ F') : IsAffineSpace B S hS F' := by
  obtain ⟨T, hT, ⟨i⟩⟩ := h
  exact ⟨T, hT, ⟨e.symm.trans i⟩⟩

/-- An affine algebraic space is an algebraic space. -/
theorem IsAffineSpace.isAlgebraicSpace {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (h : IsAffineSpace B S hS F) : IsAlgebraicSpace B S hS F := by
  obtain ⟨T, -, ⟨e⟩⟩ := h
  exact (isAlgebraicSpace_yoneda B S hS T).of_iso e.symm

/-- An affine algebraic space is quasi-compact. -/
theorem IsAffineSpace.isQuasiCompactSpace {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (h : IsAffineSpace B S hS F) : IsQuasiCompactSpace B S hS F := by
  obtain ⟨T, hT, ⟨e⟩⟩ := h
  have hP (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] [P.IsMultiplicative] :
      (P.inverseImage (BigFppfOver.toScheme B S hS)).ContainsIdentities ∧
        (P.inverseImage (BigFppfOver.toScheme B S hS)).RespectsIso :=
    ⟨MorphismProperty.ContainsIdentities.inverseImage _,
      MorphismProperty.RespectsIso.inverseImage _ _⟩
  have := (hP (@Surjective.{u})).1
  have := (hP (@Surjective.{u})).2
  have := (hP (@Etale.{u})).1
  have := (hP (@Etale.{u})).2
  have := hT
  exact ⟨T, e.inv, inferInstance, MorphismProperty.presheaf_of_isIso _ e.inv,
    isEtale_of_presheaf_etale B S hS (MorphismProperty.presheaf_of_isIso _ e.inv)⟩

/-- A finite morphism of algebraic spaces is affine. -/
theorem IsFinite.isAffineHom {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hf : IsFinite B S hS f) : IsAffineHom B S hS f := by
  intro Z g
  obtain ⟨V, p, i, hV, -, hpb⟩ := hf ((BigAffineFppf.inclusion B S hS).obj Z) Z.property g
  exact ⟨⟨V, hV⟩, i, p, hpb⟩

/-- The source of an affine morphism with affine target is affine. -/
theorem IsAffineHom.isAffineSpace_source {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hf : IsAffineHom B S hS f) (hY : IsAffineSpace B S hS Y) : IsAffineSpace B S hS X := by
  obtain ⟨T, hT, ⟨e⟩⟩ := hY
  obtain ⟨W, p, q, hpb⟩ := hf ⟨T, hT⟩ e.inv
  have : IsIso p := hpb.isIso_fst_of_isIso
  exact ⟨(BigAffineFppf.inclusion B S hS).obj W, W.property, ⟨(asIso p).symm⟩⟩

end AlgebraicGeometry.Space

end
