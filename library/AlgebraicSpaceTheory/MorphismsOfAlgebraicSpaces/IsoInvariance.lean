/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CurvesPlusStrictlyFull.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Preliminaries.Tags.StacksAttribute

/-!
# Properties of algebraic spaces under isomorphisms

## Main results

* `AlgebraicGeometry.Space.isFinite_postcomp_iso`: a finite morphism stays finite after composition
  with an isomorphism of the target.
* `AlgebraicGeometry.Space.hasEtaleLocalProperty_of_iso`: a property that is étale local on schemes
  passes to an isomorphic algebraic space.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The composition of a finite morphism of algebraic spaces with an isomorphism of its target is
finite. -/
theorem isFinite_postcomp_iso (f : F ⟶ G) (e : G ≅ H)
    (h : IsFinite B S hS f) : IsFinite B S hS (f ≫ e.hom) := by
  intro U hU ξ
  obtain ⟨V, p, i, hV, hp, hpb⟩ := h U hU (ξ ≫ e.inv)
  refine ⟨V, p, i, hV, hp, ?_⟩
  refine hpb.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e ?_ ?_ ?_ ?_ <;> simp

/-- If `F` has an étale covering by a scheme with the property `P`, then so has each `G`
isomorphic to `F`. -/
theorem hasEtaleLocalProperty_of_iso (P : ObjectProperty Scheme.{u}) (e : F ≅ G)
    (h : HasEtaleLocalProperty B S hS F P) : HasEtaleLocalProperty B S hS G P := by
  obtain ⟨U, f, hfs, hfe, hPU⟩ := h
  exact ⟨U, f ≫ e.hom, MorphismProperty.RespectsIso.postcomp _ e.hom f hfs,
    MorphismProperty.RespectsIso.postcomp _ e.hom f hfe, hPU⟩

end AlgebraicGeometry.Space
