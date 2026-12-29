/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Monomorphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchematicLocusRelative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Mathlib.CategoryTheory.Limits.EpiMono
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Preliminaries.Tags.StacksAttribute

/-!
# Monomorphisms of algebraic spaces

A morphism of algebraic spaces over a scheme `S` is a *monomorphism* when it is an
injective map of sheaves on the big fppf site of `S`, that is, a monomorphism of the
category of those sheaves. Since a morphism of algebraic spaces is a natural
transformation of presheaves, this is Mathlib's `CategoryTheory.Mono`, and the two
soriteses of the source — stability under composition and under base change — are its
general categorical counterparts.

This file proves the three assertions of the source which are specific to algebraic spaces:
that monomorphy of a morphism of algebraic spaces may equivalently be read in the category
of algebraic spaces or off the relative diagonal, that monomorphy is local on the target and
may be tested on affine schemes, and that an immersion is a monomorphism and therefore
separated.

## Main results

* `AlgebraicGeometry.Space.mono_of_isImmersion` and
  `AlgebraicGeometry.Space.isSeparated_of_isImmersion`: **Stacks 042R**, an immersion is a
  monomorphism, and is separated.

## Implementation notes

Taking `CategoryTheory.Mono` as the definition rather than introducing a predicate makes
both formulations of the source available at once: `Mono f` for a natural transformation
`f` is equivalent to injectivity of each of its components, by
`CategoryTheory.NatTrans.mono_iff_mono_app`. Downstream statements use `[Mono f]`.

The equivalence of the three conditions of Tag 042M is read off two cartesian squares. In the
category of algebraic spaces the relative diagonal of `f` is Mathlib's
`CategoryTheory.Limits.pullback.diagonal`, and `CategoryTheory.Limits.pullback.isIso_diagonal_iff`
is already the equivalence of conditions (2) and (3) there. For conditions (1) and (2) only
one implication is formal — the inclusion of the full subcategory is faithful, so it reflects
monomorphisms; the other uses that the presheaf fibre product of `f` with itself is a fibre
product in the category of algebraic spaces,
`AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct`, and that monomorphy of `f` is
equality of the two projections of any such square,
`CategoryTheory.mono_iff_fst_eq_snd`.

Locality on the target, Tag 042Q, rests on one statement of general site theory, recorded here
as a private lemma: if the source of `f : X ⟶ Y` is a sheaf, if a family `g i : V i ⟶ Y`
induces a locally surjective morphism out of the coproduct of the `V i`, and if every base
change of `f` along a `g i` is a monomorphism, then `f` is a monomorphism. Monomorphy of the
base changes makes `f` *locally* injective, which for a separated — in particular a sheaf —
source is injectivity. The three implications into condition (1) are that lemma applied to the
one-member family of a surjective étale chart, to a Zariski covering of the target, and to the
affine opens of a surjective étale chart. In the last case the chart contributes its own local
surjectivity, by
`AlgebraicGeometry.Space.isLocallySurjective_of_presheafSurjective_etale`, and the affine opens
contribute theirs, by `AlgebraicGeometry.BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion`.
Condition (4) is phrased, following Tag 03ME and Tag 03FR, with surjectivity on points and
étaleness of charts; those are exchanged for the relatively representable properties the proof
consumes by `AlgebraicGeometry.Space.presheafSurjective_iff_isSurjective_yoneda` and
`AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda`.

Tag 042N, that a monomorphism of algebraic spaces is separated, is
`AlgebraicGeometry.Space.isSeparated_of_mono` in
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Stacks/RelativeDiagonalMonomorphism.lean`,
where it is stated for
an arbitrary morphism of presheaves; it is not restated here. The separatedness half
of Tag 042R is proved directly from monomorphy of the immersion, since the relative diagonal of
a monomorphism is an isomorphism and an isomorphism of presheaves is a closed immersion in the
sense of `CategoryTheory.MorphismProperty.presheaf`.

Injectivity on points is Tag 06RV, proved in
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Spaces/PointsMono.lean` for an arbitrary
morphism of presheaves
on the big fppf site; this file imports it rather than repeating it.

## References

* [Stacks Project, Tag 042L](https://stacks.math.columbia.edu/tag/042L)
* [Stacks Project, Tag 042M](https://stacks.math.columbia.edu/tag/042M)
* [Stacks Project, Tag 042O](https://stacks.math.columbia.edu/tag/042O)
* [Stacks Project, Tag 042P](https://stacks.math.columbia.edu/tag/042P)
* [Stacks Project, Tag 042Q](https://stacks.math.columbia.edu/tag/042Q)
* [Stacks Project, Tag 042R](https://stacks.math.columbia.edu/tag/042R)
* [Stacks Project, Tag 06RV](https://stacks.math.columbia.edu/tag/06RV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Immersions -/

/-- **Stacks 042R.** An immersion of algebraic spaces over `S` is a monomorphism: an immersion
of schemes is a monomorphism, and a morphism of presheaves all of whose represented base
changes are monomorphisms is a monomorphism. -/
@[stacks 042R "monomorphism"]
theorem mono_of_isImmersion {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : IsImmersion B S hS f) : Mono f := by
  have hP : MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS) ≤ MorphismProperty.monomorphisms _ := by
    intro U V m hm
    have : _root_.AlgebraicGeometry.IsImmersion ((BigFppfOver.toScheme B S hS).map m) := hm
    exact (BigFppfOver.toScheme B S hS).mono_of_mono_map
      (inferInstanceAs (Mono ((BigFppfOver.toScheme B S hS).map m)))
  exact MorphismProperty.presheaf_monomorphisms_le_monomorphisms f
    (MorphismProperty.relative_monotone (F := yoneda) hP f hf)

/-- **Stacks 042R.** An immersion of algebraic spaces over `S` is separated: it is a
monomorphism, so its relative diagonal is an isomorphism, and an isomorphism of presheaves is
a closed immersion. -/
@[stacks 042R "separatedness", ega "I 5.5.1" "(i) immersions"]
theorem isSeparated_of_isImmersion {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : IsImmersion B S hS f) : IsSeparated B S hS f := by
  have : Mono f := mono_of_isImmersion B S hS hf
  have : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).ContainsIdentities := by
    refine ⟨fun T ↦ ?_⟩
    change _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map (𝟙 T))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  have : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  exact MorphismProperty.presheaf_of_isIso _ (pullback.diagonal f)

end AlgebraicGeometry.Space

end
