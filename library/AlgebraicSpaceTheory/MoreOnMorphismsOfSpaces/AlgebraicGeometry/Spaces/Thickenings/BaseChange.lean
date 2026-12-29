/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Thickenings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ZeroScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.Tags.StacksAttribute

/-!
# Base change of a thickening of an algebraic space

Let `X' ⟶ Y'` be a morphism of algebraic spaces over a scheme `S` and let `Y ⊂ Y'` be a
thickening, that is a closed subspace whose inclusion is bijective on points. Its inverse
image `Y ×_{Y'} X' ⊂ X'` is then a thickening of `X'`, and the inclusion of the inverse image
sits in a canonical commutative square over the inclusion of `Y`.

## Main results

* `AlgebraicGeometry.Space.isThickening_preimage`: the inverse image of a thickening is a
  thickening.

## Implementation notes

A closed subspace is a subfunctor of its ambient algebraic space, and its inverse image along
a morphism is the pointwise preimage `CategoryTheory.Subfunctor.preimage`, which
`CategoryTheory.Subfunctor.isPullback_preimage` identifies with the fibre product. Closedness
of the inverse image is Stacks 083Q; what is proved here is that bijectivity on points is
inherited, which is base change of a surjective morphism of algebraic spaces (Stacks 03MH)
applied to the square that the identification supplies.

Parts of the source lemma that measure the *order* of the thickening — that a base change of a
first-order, finite-order or `n`th-order thickening again has that order — are not stated here,
because they are phrased through the chartwise defining ideal of
`StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/Order.lean`, which this file does not import.
They are proved in `StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/BaseChangeOrder.lean`, as
`AlgebraicGeometry.Space.isNthOrderThickening_preimage` and its first- and finite-order
corollaries, which carry the remaining parts of the tag.

**The composition laws hold on the nose.**  Iterating the construction along `ψ : V ⟶ U` and
`φ : U ⟶ X` produces no comparison data: the subfunctor `(ψ ≫ φ)⁻¹(Z)` *is* `ψ⁻¹(φ⁻¹(Z))` and
the projection to `Z` *is* the composite of the two projections, both by `rfl`, since the
sections of an inverse image are a set-theoretic preimage and `Set.preimage_comp` is `rfl`.
The three laws below are therefore stated as plain equalities with no `CategoryTheory.eqToHom`.
They are the two bookkeeping ingredients of the functoriality in the étale source of
[Stacks Project, Tag 04CO], whose remaining ingredients are the pasting law
`AlgebraicGeometry.Space.conormalPullbackCompIso_paste_app` and the compatibility of the
Stacks 03LW comparison with composition,
`AlgebraicGeometry.Space.modulePullbackCompIsoEtaleRestriction`.

## References

* [Stacks Project, Tag 09ZX](https://stacks.math.columbia.edu/tag/09ZX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 09ZX.** The inverse image of a thickening `Y ⊂ Y'` along a morphism of algebraic
spaces `f : X' ⟶ Y'` is a thickening of `X'`. -/
@[stacks 09ZX "base change of a thickening"]
theorem isThickening_preimage {Y' X' : AlgebraicSpaces B S hS} (Y : Subfunctor Y'.1)
    (f : X' ⟶ Y') (hY : IsThickening B S hS Y' Y) :
    IsThickening B S hS X' (Y.preimage f.hom) := by
  have hpre : IsClosedSubspace B S hS (Y.preimage f.hom) :=
    isClosedSubspace_preimage B S hS f.hom Y Y'.property X'.property hY.1
  refine ⟨hpre, ?_⟩
  let Y₀ : AlgebraicSpaces B S hS := ⟨Y.toFunctor, hY.1.1⟩
  let X₀ : AlgebraicSpaces B S hS := ⟨(Y.preimage f.hom).toFunctor, hpre.1⟩
  let q : X₀ ⟶ Y₀ := ObjectProperty.homMk (Y.fromPreimage f.hom)
  let p : X₀ ⟶ X' := ObjectProperty.homMk (Y.preimage f.hom).ι
  let g : Y₀ ⟶ Y' := ObjectProperty.homMk Y.ι
  have hpull : IsPullback q p g f :=
    IsPullback.of_map_of_faithful (ObjectProperty.ι _)
      (Subfunctor.isPullback_preimage f.hom Y)
  exact isSurjective_of_isPullback B S hS hpull hY.2

add_to_stacks 09ZX "cartesian square" CategoryTheory.Subfunctor.isPullback_preimage

end AlgebraicGeometry.Space

end
