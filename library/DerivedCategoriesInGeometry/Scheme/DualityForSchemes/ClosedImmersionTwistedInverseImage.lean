/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionTwistedInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.ClosedImmersion.ClosedQuotient
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionRightAdjointSheafHom
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeNoetherian
public import Preliminaries.Tags.StacksAttribute
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardAnyModel

/-!
# The twisted inverse image of a closed immersion of `FTS S`

Let `i : X ⟶ Y` be a closed immersion of schemes separated and of finite type over a Noetherian
base, that is, a morphism of the category `AlgebraicGeometry.FTS` of [Stacks, Tag 0F42] whose
underlying morphism of schemes is a closed immersion. Then the twisted inverse image `i^!` is
derived sheaf Hom out of the structure sheaf of the closed subscheme,
`i^!(-) = R𝓗om_{𝒪_Y}(𝒪_X, -)`.

This is [Stacks, Tag 0AA2] (Lemma 48.17.4), whose proof in the source reads in full: *"This is a
restatement of Lemma 48.9.7"*, the latter being [Stacks, Tag 0A9X].

## Main definitions

* `DCAG.Duality.IsDerivedSheafHomRightAdjoint` — the conclusion of [Stacks, Tag 0A9X] for one
  closed immersion and one candidate right adjoint: the right adjoint agrees, on bounded-below
  complexes with quasi-coherent cohomology, with the right derived functor of sheaf Hom with
  exact support of [Stacks, Tag 0A76].
* `DCAG.Duality.affineHomQuasiCoherentDerivedPushforward` — the restriction of `Ri_*` to the
  quasi-coherent derived categories for an affine morphism, with no quasi-coherence hypothesis
  supplied.

## Main results

* `DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_isAffineHom` — part (1) of
  [Stacks, Tag 08D5] for an affine morphism, at the derived category in force here.

## Implementation notes

The twisted inverse image is taken as an *explicit parameter together with its characterising
hypothesis*: the functor `a` and an adjunction
`DCAG.Duality.affineHomQuasiCoherentDerivedPushforward i.left ⊣ a` are arguments. Nothing is
constructed, chosen, or assumed to exist — the existence of a right adjoint is [Stacks, Tag 0A9E],
which is not available unconditionally in this tree:
`DCAG.Duality.DerivedPushforward.isLeftAdjoint_qcqsRestrictedDerivedPushforward` is that tag
for a quasi-compact quasi-separated morphism with quasi-compact target, and it still carries
[Stacks, Tag 08DZ] — proved only at `CategoryTheory.HasDerivedCategory.standard`, hence about a
different category — and [Stacks, Tag 09IS], which is not proved at all. This is the idiom of
`DCAG.Duality.sheafyTrace`, and it is
why the statement needs no compactification of `i`. It is also the idiom of [Stacks, Tag 0A9X]
itself: `DCAG.Duality.isDerivedSheafHomRightAdjoint_of_pseudoCoherent` takes the same pair of
arguments, and a right adjoint being unique up to canonical isomorphism, a statement about an
arbitrary one is a statement about `i^!`.

That the derived direct image restricts to the quasi-coherent derived categories at all is *not*
a hypothesis: a closed immersion is an affine morphism, so part (1) of [Stacks, Tag 08D5] applies,
and `DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_isAffineHom` reads
`AlgebraicGeometry.AnyModel.isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom` at
the model in force. The functor the adjunction is about is therefore the canonical
`DCAG.Duality.affineHomQuasiCoherentDerivedPushforward`, not one depending on a supplied proof.

The content of [Stacks, Tag 0A9X] enters through the predicate
`DCAG.Duality.Tag0A9XHypothesis`, which quantifies that tag's conclusion over all closed
immersions of schemes satisfying the hypotheses it asks for. The *restatement* is proved against
that predicate as a hypothesis `h0A9X` by
`DCAG.Duality.isDerivedSheafHomRightAdjoint_of_fts`: in Situation 48.16.1 those hypotheses --
quasi-compactness and quasi-separatedness of the target, and pseudo-coherence of the immersion --
are automatic, by `AlgebraicGeometry.FTS.compactSpace`,
`AlgebraicGeometry.IsLocallyNoetherian.quasiSeparatedSpace` and
`AlgebraicGeometry.FTS.pseudoCoherent_left_of_isClosedImmersion`.

The predicate is then *proved*, not assumed: `DCAG.Duality.tag0A9XHypothesis` is
`DCAG.Duality.tag0A9X` — the content of [Stacks, Tag 0A9X], in
`Scheme/DualityForSchemes/ClosedImmersionRightAdjointSheafHom.lean`, stated there in
the uniform form this file consumes — instantiated at
`DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_isAffineHom`, the quasi-coherence
proof a closed immersion supplies on its own. So [Stacks, Tag 0AA2] holds with no hypothesis
about [Stacks, Tag 0A9X] at all, which is
`DCAG.Duality.isDerivedSheafHomRightAdjoint_of_fts_closedImmersion`. Both forms are kept: the
reduction is the restatement step on its own, independent of how [Stacks, Tag 0A9X] is proved.

Both derived categories are taken here at `HasDerivedCategory.standard`, by the local attribute
below, and that is now a choice of *this* file and not of the tag it consumes:
`DCAG.Duality.IsDerivedSheafHomRightAdjointAtModel` and
`DCAG.Duality.isDerivedSheafHomRightAdjointAtModel_of_compactSpace` carry the model of each
derived category as an instance parameter, so they are available at the locally small model of
[Stacks, Tag 079Q] too. The local attribute carries priority `10000` because the import closure
supplies global instances of the same class, through
`Scheme/DerivedCategoriesOfSchemes/AffineDerivedEquivalenceStandard.lean`.

The standard model is not, however, a model at which the hypotheses of this statement can be
met: the `a` and `adj` it takes are a right adjoint of `Ri_*` on `D_QCoh`, and that is produced
by [Stacks, Tag 0A9E] only at the locally small model, Brown representability needing the direct
sums indexed by the morphism universe. A caller holding the [Stacks, Tag 0A9E] adjunction wants
`DCAG.Duality.isDerivedSheafHomRightAdjoint_twistedInverseImage` of
`StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionRightAdjointLocallySmall.lean`, which is
[Stacks, Tag 0A9X] with `a` supplied, rather than this restatement of it for `FTS S`.

## References

* [Stacks Project, Tag 0AA2](https://stacks.math.columbia.edu/tag/0AA2)
* [Stacks Project, Tag 0A9X](https://stacks.math.columbia.edu/tag/0A9X)
* [Stacks Project, Tag 0A76](https://stacks.math.columbia.edu/tag/0A76)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 0F42](https://stacks.math.columbia.edu/tag/0F42)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace DCAG.Duality

/-- **Derived direct image along an affine morphism of schemes preserves quasi-coherent
cohomology.** This is part (1) of [Stacks, Tag 08D5] for an affine morphism, read at the standard
derived category; it is what makes `Ri_*` restrict to `D_QCoh` with no hypothesis supplied, for
`i` a closed immersion.

It is the model-free
`AlgebraicGeometry.AnyModel.isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom`,
which being stated at an arbitrary chosen model of the two derived categories is available at the
model in force here. -/
theorem isQuasicoherent_homology_derivedPushforward_of_isAffineHom {Z W : Scheme.{u}} (i : Z ⟶ W)
    [IsAffineHom i] (K : quasiCoherentDerivedCategory Z) (n : ℤ) :
    ((DerivedCategory.homologyFunctor W.Modules n).obj
      ((derivedPushforward i).obj K.obj)).IsQuasicoherent :=
  AnyModel.isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom i K.obj K.2 n

/-- **The restriction of `Ri_*` to `D_QCoh` for an affine morphism of schemes**, with no
quasi-coherence hypothesis supplied: it is discharged by
`DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_isAffineHom`. A closed immersion is
affine, so this is the functor `Ri_* : D_QCoh(𝒪_Z) ⥤ D_QCoh(𝒪_W)` whose right adjoint is `i^!`. -/
abbrev affineHomQuasiCoherentDerivedPushforward {Z W : Scheme.{u}} (i : Z ⟶ W) [IsAffineHom i] :
    quasiCoherentDerivedCategory Z ⥤ quasiCoherentDerivedCategory W :=
  quasiCoherentDerivedPushforward i (isQuasicoherent_homology_derivedPushforward_of_isAffineHom i)

end DCAG.Duality

end
