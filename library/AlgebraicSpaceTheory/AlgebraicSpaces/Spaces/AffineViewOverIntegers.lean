/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineViewOverIntegers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeReflectsRepresentable

/-!
# Affineness of an algebraic space does not depend on the base

## Main results

* `AlgebraicGeometry.Space.isAffineSpace_viewOverIntegers_iff`

## References

* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
* [Stacks Project, Tag 03BS](https://stacks.math.columbia.edu/tag/03BS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A presheaf on the big fppf site of `S` is an affine scheme over `S` if and only if it is one
when viewed over the terminal scheme. -/
theorem isAffineSpace_viewOverIntegers_iff (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} :
    IsAffineSpace B (⊤_ Scheme.{u}) B.contains_terminal (viewOverIntegers B S hS F) ↔
      IsAffineSpace B S hS F := by
  constructor
  · rintro ⟨T, hT, ⟨e⟩⟩
    obtain ⟨T', hT', ⟨e'⟩⟩ := OverShriek.exists_left_eq_nonempty_iso_yoneda _ e
    have hX : (BigFppfOver.toScheme B S hS).obj T' =
        (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj T :=
      congrArg B.inclusion.obj hT'
    exact ⟨T', hX ▸ hT, ⟨e'⟩⟩
  · rintro ⟨T, hT, ⟨e⟩⟩
    exact ⟨(Over.map _).obj T, hT,
      ⟨(OverShriek.relocalizePresheafFunctor _).mapIso e ≪≫
        (OverShriek.relocalizeYonedaIso _).app T⟩⟩

end AlgebraicGeometry.Space
