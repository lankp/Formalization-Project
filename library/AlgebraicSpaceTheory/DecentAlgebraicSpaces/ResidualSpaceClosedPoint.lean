/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ResidualSpaceClosedPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceUniqueness

/-!
# Residual spaces at closed points

Let `X` be a locally Noetherian algebraic space and `f : Z ⟶ X` a residual space of `X` at a point
`x`.  Then `x` is a closed point of `|X|` if and only if `f` is a closed immersion.

## Main results

* `AlgebraicGeometry.Space.IsResidualSpaceAt.isClosed_singleton_iff_isClosedImmersion`: the
  statement above (Stacks 0H1U).

## References

* [Stacks Project, Tag 06QZ](https://stacks.math.columbia.edu/tag/06QZ)
* [Stacks Project, Tag 06R0](https://stacks.math.columbia.edu/tag/06R0)
* [Stacks Project, Tag 0H1U](https://stacks.math.columbia.edu/tag/0H1U)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

attribute [local instance] pointTopology

/-- **Stacks 0H1U.**  Let `X` be a locally Noetherian algebraic space and `f : Z ⟶ X` a residual
space of `X` at `x`.  Then `x` is a closed point of `|X|` if and only if `f` is a closed immersion.

If `x` is closed, then the reduced closed subspace on `{x}` is a residual space at `x`, hence
isomorphic to `Z` over `X`. -/
@[stacks 0H1U "stated for any residual space of `X` at `x`"]
theorem IsResidualSpaceAt.isClosed_singleton_iff_isClosedImmersion
    (hX : IsAlgebraicSpace B S hS X)
    (hN : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    {x : points B S hS X} {f : Z ⟶ X} (hf : IsResidualSpaceAt B S hS X x f) :
    _root_.IsClosed ({x} : Set (points B S hS X)) ↔ IsClosedImmersion B S hS f := by
  refine ⟨fun hx ↦ ?_,
    isClosed_singleton_of_isClosedImmersion_of_isResidualSpaceAt B S hS hX x f hf⟩
  obtain ⟨e, he, -⟩ := existsUnique_iso_of_isResidualSpaceAt B S hS hX _ f
    (isResidualSpaceAt_ι_reducedClosedSubspace B S hS hX hN x hx) hf
  have : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso := MorphismProperty.RespectsIso.inverseImage _ _
  rw [← he]
  exact MorphismProperty.RespectsIso.precomp (MorphismProperty.presheaf _) e.hom _
    (isClosedImmersion_ι_reducedClosedSubspace B S hS hX {x} hx)

end AlgebraicGeometry.Space

end
