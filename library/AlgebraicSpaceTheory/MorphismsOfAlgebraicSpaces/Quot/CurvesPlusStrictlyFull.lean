/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CurvesPlusStrictlyFull.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Quot.CurveFamilies
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces

/-!
# Strict fullness of the substack of curves with finite singular locus (Stacks 0DZW)

The defining condition `AlgebraicGeometry.IsFiniteNonSmoothLocus` of the subcategory `Curves⁺`
of Stacks 0DZW is invariant under isomorphism of families of curves, so `Curves⁺` is a
*strictly full* subcategory of the category of families of curves: it is cut out by a property
of objects that is closed under isomorphisms, which is the first of the three conditions
making it an open substack.

The condition asks for a closed subspace of the total space whose points are exactly the
non-smooth points, which is reduced and finite over the base. An isomorphism of families of
curves is an isomorphism of total spaces over an isomorphism of base schemes, so the subspace
is transported by taking its image along the isomorphism of total spaces, and each of the four
clauses is transported by one of the invariance lemmas proved here.

## Main results

* `AlgebraicGeometry.Space.isFinite_precomp_iso`,
  `AlgebraicGeometry.Space.isFinite_postcomp_iso`: finiteness of a morphism of algebraic
  spaces is unchanged by composing with an isomorphism on either side.
* `AlgebraicGeometry.Space.hasEtaleLocalProperty_of_iso`: an étale-local property of an
  algebraic space is carried along an isomorphism.

## Implementation notes

The invariance lemmas for the subspace conditions and for smoothness go through
`CategoryTheory.MorphismProperty.RespectsIso`, which `CategoryTheory.MorphismProperty.presheaf`
carries because relative representability is stable under base change; no new descent argument
is needed. Finiteness of Stacks 03ZP is not phrased as a `MorphismProperty`, so its two
invariance lemmas transport the defining pullback square by hand.

Only the first of the three conditions defining an open substack is proved here. The other two
— that `Curves⁺` is an algebraic stack and that its inclusion is a representable open immersion
— rest on the algebraicity of the stack of curves (Stacks 0D5A) and are not proved here.

## References

* [Stacks Project, Tag 0DZW](https://stacks.math.columbia.edu/tag/0DZW)
* [Stacks Project, Tag 001D](https://stacks.math.columbia.edu/tag/001D)
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Finiteness of a morphism of algebraic spaces is unchanged by postcomposing with an
isomorphism of the target. -/
theorem isFinite_postcomp_iso (f : F ⟶ G) (e : G ≅ H)
    (h : IsFinite B S hS f) : IsFinite B S hS (f ≫ e.hom) := by
  intro U hU ξ
  obtain ⟨V, p, i, hV, hp, hpb⟩ := h U hU (ξ ≫ e.inv)
  refine ⟨V, p, i, hV, hp, ?_⟩
  refine hpb.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e ?_ ?_ ?_ ?_ <;> simp

/-- An étale-local property of an algebraic space is carried along an isomorphism of
presheaves: the atlas witnessing it on the source composes with the isomorphism. -/
theorem hasEtaleLocalProperty_of_iso (P : ObjectProperty Scheme.{u}) (e : F ≅ G)
    (h : HasEtaleLocalProperty B S hS F P) : HasEtaleLocalProperty B S hS G P := by
  obtain ⟨U, f, hfs, hfe, hPU⟩ := h
  exact ⟨U, f ≫ e.hom, MorphismProperty.RespectsIso.postcomp _ e.hom f hfs,
    MorphismProperty.RespectsIso.postcomp _ e.hom f hfe, hPU⟩

end AlgebraicGeometry.Space

end
