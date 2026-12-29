/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralSchemeCoverDenseCompactification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImmersionFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactSchemeTheoreticImageDense
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactSchemeTheoreticDensity
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Stacks.ImmersionIntoQuotientStackSubspace

/-!
# Making a relative compactification scheme-theoretically dense

Let `j : U ⟶ Y` be a quasi-compact open immersion of algebraic spaces over a scheme `S` and let
`π : Y ⟶ X` be integral. The sentence "we may and do assume that `j(U)` is scheme theoretically
dense in `Y`" of the proof of Stacks 09YB replaces `Y` by the scheme-theoretic closure of `j(U)`
in it. This file carries out that replacement.

The intermediate space is the scheme-theoretic image of Stacks 082X. The whole content is
already in the library:

* it is a closed subspace of `Y`
  (`AlgebraicGeometry.Space.isClosedSubspace_schemeTheoreticImageSubfunctor`), so it is integral
  over `Y` by Stacks 081Y and hence integral over `X` by Stacks 03ZR;
* `U` maps to it by an *open* immersion, which is the quasi-compact case of Stacks 088G
  (`AlgebraicGeometry.Space.isOpenImmersion_toSchemeTheoreticImage`);
* that morphism has scheme-theoretic image everything
  (`AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_toSchemeTheoreticImage_eq_top`).

The last of these is the scheme-theoretic closure of the *range* being everything, and Stacks
0835 turns that into genuine scheme-theoretic density because the inclusion of the range is
quasi-compact — which it is, being an isomorphism away from the quasi-compact `j`.

## Implementation notes

**Why the range and not the morphism.** `AlgebraicGeometry.Space.IsSchemeTheoreticallyDense` is
a predicate on a *subfunctor*, so the statement is about `CategoryTheory.Subfunctor.range` of the
morphism onto the image rather than about that morphism. The two are reconciled by
`CategoryTheory.Subfunctor.toRange` being an isomorphism — the morphism is a monomorphism,
being an open immersion — together with
`AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_comp_of_epi`, which says the
scheme-theoretic image does not see precomposition with an epimorphism.

**Quasi-compactness of the inclusion** is needed twice: once as a hypothesis of Stacks 088G, and
once as the hypothesis of Stacks 0835 under which "the scheme-theoretic closure is everything"
is equivalent to scheme-theoretic density. In the source it is the word "quasi-compact" in
"quasi-compact open immersion", which is what Stacks 0ABS delivers.

**Nothing here is a Stacks statement in its own right**, so nothing carries a tag; it is the
reduction step of the proof of Stacks 09YB, assembled from tagged results.

## References

* [Stacks Project, Tag 09YB](https://stacks.math.columbia.edu/tag/09YB)
* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
* [Stacks Project, Tag 0834](https://stacks.math.columbia.edu/tag/0834)
* [Stacks Project, Tag 0835](https://stacks.math.columbia.edu/tag/0835)
* [Stacks Project, Tag 088G](https://stacks.math.columbia.edu/tag/088G)
* [Stacks Project, Tag 081U](https://stacks.math.columbia.edu/tag/081U)
* [Stacks Project, Tag 081Y](https://stacks.math.columbia.edu/tag/081Y)
* [Stacks Project, Tag 03ZR](https://stacks.math.columbia.edu/tag/03ZR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {U X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The morphism from the source of a quasi-compact morphism onto its scheme-theoretic image is
quasi-compact: the square exhibiting it as a base change of the morphism along the inclusion of
the image is cartesian, the inclusion being a monomorphism. -/
theorem isQuasiCompact_toSchemeTheoreticImage (f : U ⟶ Y) (hq : IsQuasiCompact B S hS f) :
    IsQuasiCompact B S hS (toSchemeTheoreticImage B S hS f) := by
  have hmono : Mono (schemeTheoreticImageSubfunctor B S hS f).ι := inferInstance
  have hsq : IsPullback (𝟙 U) (toSchemeTheoreticImage B S hS f)
      (toSchemeTheoreticImage B S hS f ≫ (schemeTheoreticImageSubfunctor B S hS f).ι)
      (schemeTheoreticImageSubfunctor B S hS f).ι :=
    IsPullback.of_horiz_isIso_mono (CommSq.mk (by rw [Category.id_comp]))
  rw [toSchemeTheoreticImage_ι] at hsq
  exact isQuasiCompact_of_isPullback B S hS hsq hq

end AlgebraicGeometry.Space

end
