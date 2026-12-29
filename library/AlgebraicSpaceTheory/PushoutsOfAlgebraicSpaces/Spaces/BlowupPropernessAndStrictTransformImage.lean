/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupPropernessAndStrictTransformImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowup
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.ProperMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage

/-!
# Properness of blowups, and the image of a space in an admissible blowup

Let `S` be a scheme and let `X` be an algebraic space over `S`.  Two statements about blowups of
`X` are treated here.

The first is that a blowup `b : X' ⟶ X` of `X` in a closed subspace `Z ⊆ X` cut out by an ideal
of finite type is a proper morphism, Stacks 085Z.

The second, Stacks 0F49, concerns a morphism `X ⟶ T` and a morphism `Y ⟶ T` of algebraic spaces
over `S`, an open subspace `U ⊆ X`, and a quasi-compact morphism `V ⟶ X ×_T Y` whose composite
with the first projection factors through `U`.  Writing `Z ⊆ X ×_T Y` for the scheme-theoretic
image of that morphism and `b : X' ⟶ X` for a `U`-admissible blowup, the scheme-theoretic image
of `V ⟶ X' ×_T Y` is the strict transform of `Z` with respect to `b`.

The base algebraic space of the source is written `T` here, the name `B` being taken by the
ambient big fppf site; and `X' ×_T Y` is spelled `(X ×_T Y) ×_X X'`, which is the shape the
strict transform of `AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform` lives
over and which
is canonically the same algebraic space.

## Main results

* `AlgebraicGeometry.Space.isProper_of_isAdmissibleBlowup` reads the same statement off for a
  `U`-admissible blowup of Stacks 086B.

## What is assumed

Neither statement here is proved unconditionally, and each carries the inputs it is missing as
explicit, named hypotheses.  **A hypothesis-carrying statement is not the tag proved outright**,
and the clause string of the Stacks 0F49 attribute says so.

**The hypotheses below are of two different kinds, and the difference decides where an
attribute may go.**  `hRelativeProj`, `hfac` and `himm` are *upstream*: each is the conclusion
of an earlier tag, and each is strictly weaker than, and logically prior to, the conclusion it
is used to reach.  A statement resting only on those is a conditional proof,
and may carry its tag.  `hdense` is *not* upstream: it is one of the two inclusions making up
the equality of Stacks 0F49, so a statement of that equality resting on `hdense` has half of
its own conclusion among its hypotheses.  Such a statement may not carry the tag, and
`AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_eq_strictTransformInAmbient` does not.

* `hRelativeProj`, in `AlgebraicGeometry.Space.isProper_of_isBlowupAlong`, asks for *some*
  proper blowup of `X` in the given centre.  That is the content of Stacks 085R together with
  the construction of Stacks 085Q, which builds the blowup as the relative `Proj` of the Rees
  algebra and so rests on relative `Proj` for algebraic spaces, Stacks 084A and 084B.  The
  hypothesis is not needed for Stacks 085Z:
  `AlgebraicGeometry.Space.isProper_of_isBlowupAlong_of_isFinitePresentation`, in
  `AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupPropernessReesChart`, which imports
  this module,
  proves the tag without it.
* `hfac`, in
  `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_le_strictTransformInAmbient`, asks
  that the lift of `V` to `(X ×_T Y) ×_X X'` factor through the strict transform.  In the source
  this is the morphism `V ⟶ Z'` that the proof uses without comment: `V` lies over `U`, the
  blowup is an isomorphism away from its centre by Stacks 085T part (1), and the centre is
  disjoint from `U`, so over `U` the strict transform of `Z` agrees with `Z`.  Stacks 085T is
  not available, for the same reason as above.
* `himm` asks that the image of the strict transform in `(X ×_T Y) ×_X X'` be a closed subspace.
  That is step (1) of the source's proof, which identifies the strict transform as a closed
  subspace of `X' ×_X Z`; the identification of a strict transform with a base change is
  Stacks 0863 part (2).
* `hdense` asks that this image be contained in the scheme-theoretic image of the lift, given
  the quasi-compactness of the lift that this file proves.  This is steps (4) and (5) of the
  source's proof: Stacks 082Z gives that the two agree away from the exceptional divisor, and
  the strict transform has no nonzero sections of its structure sheaf supported on the
  exceptional divisor, which is Stacks 0863 part (3) together with the preamble of the section
  containing Stacks 0862.  The "what is not proved" section of
  `AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform` records that this preamble
  is exactly
  what the library lacks.  **This hypothesis is the reverse inclusion of the equality of
  Stacks 0F49**, not an upstream statement, which is why only the inclusion theorem and not the
  equality carries the tag.

Nothing is weakened in exchange.  The conclusion of
`AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_le_strictTransformInAmbient` is one
of the two inclusions making up what Stacks 0F49 asserts, and is tagged as that inclusion and
not as the equality.

## Implementation notes

`AlgebraicGeometry.Space.isProper_of_isBlowupAlong` treats Stacks 085Z through the universal
property, not through the construction.  Being the blowup of `X` in `Z` is
`AlgebraicGeometry.Space.IsBlowupAlong`, finality in the category of
Stacks 085U, so any two blowups of `X` in `Z` are isomorphic over `X` by
`AlgebraicGeometry.Space.IsBlowupAlong.exists_iso`; properness is invariant under
precomposition with an isomorphism because `AlgebraicGeometry.Space.properProperty` is
stable under base change, hence respects isomorphisms.  So the properness of one blowup in a
given centre is the properness of every blowup in that centre, and the missing input is confined
to the existence half.

The finite-type condition on the ideal cutting out the centre is spelled, as in Stacks 086B and
in `AlgebraicGeometry.Space.IsAdmissibleBlowup`, as finite presentation of the closed immersion
of the centre; it enters only as the antecedent of `hRelativeProj`, which is where the source
uses it.

For Stacks 0F49 the exceptional divisor is `Zc.1.preimage b.hom`, the inverse image of the
centre along the blowup, which is the subspace `E` of the source.  The strict transform is
`AlgebraicGeometry.Space.strictTransform` of Stacks 0862 applied to the scheme-theoretic image
`Z` viewed as an algebraic space over `X`, so it is a closed subspace of `Z ×_X X'`, and
`AlgebraicGeometry.Space.strictTransformInAmbient` is its image in `(X ×_T Y) ×_X X'` under the
morphism induced by the closed immersion of `Z` into `X ×_T Y`.

## References

* [Stacks Project, Tag 085Z](https://stacks.math.columbia.edu/tag/085Z)
* [Stacks Project, Tag 0F49](https://stacks.math.columbia.edu/tag/0F49)
* [Stacks Project, Tag 085R](https://stacks.math.columbia.edu/tag/085R)
* [Stacks Project, Tag 085T](https://stacks.math.columbia.edu/tag/085T)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 0863](https://stacks.math.columbia.edu/tag/0863)
* [Stacks Project, Tag 082Z](https://stacks.math.columbia.edu/tag/082Z)
* [Stacks Project, Tag 03KS](https://stacks.math.columbia.edu/tag/03KS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Pullbacks of presheaves on `BigFppfOver B S hS` (instance search times out without this
shortcut). -/
local instance (priority := high) hasPullback_presheaf_BlowupPropernessAndStrictTransformImage
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### The ambient fibre products of Stacks 0F49 -/

section Ambient

variable {T X Y X' : AlgebraicSpaces B S hS}

/-- The first projection `pr_X : X ×_T Y ⟶ X`. -/
noncomputable abbrev fiberProductFirst (p : X ⟶ T) (q : Y ⟶ T) :
    AlgebraicSpaces.fiberProduct B S hS p q ⟶ X :=
  ObjectProperty.homMk (pullback.fst p.hom q.hom)

/-- A closed subspace of an algebraic space over `S`, as an algebraic space over `S`. -/
abbrev closedSubspaceSpace (W : AlgebraicSpaces B S hS) (Z : ClosedSubspaces B S hS W.1) :
    AlgebraicSpaces B S hS :=
  ⟨Z.1.toFunctor, Z.2.1⟩

/-- A closed subspace `Z ⊆ X ×_T Y`, viewed as an algebraic space over `X` through the first
projection.  The strict transform of `Z` with respect to a blowup of `X` is taken along this
morphism. -/
noncomputable abbrev closedSubspaceFirst (p : X ⟶ T) (q : Y ⟶ T)
    (Z : ClosedSubspaces B S hS (AlgebraicSpaces.fiberProduct B S hS p q).1) :
    closedSubspaceSpace B S hS (AlgebraicSpaces.fiberProduct B S hS p q) Z ⟶ X :=
  ObjectProperty.homMk (Z.1.ι ≫ (fiberProductFirst B S hS p q).hom)

/-- The morphism `Z ×_X X' ⟶ (X ×_T Y) ×_X X'` induced by the closed immersion of a closed
subspace `Z ⊆ X ×_T Y`, along which the strict transform of `Z` is viewed inside `X' ×_T Y`.

It is a closed immersion, being a base change of the closed immersion of `Z`; that this is so is
step (1) of the source's proof of Stacks 0F49, and it is not proved here but asked for as the
hypothesis `himm` of
`AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_le_strictTransformInAmbient`. -/
noncomputable def strictTransformToAmbient (p : X ⟶ T) (q : Y ⟶ T) (b : X' ⟶ X)
    (Z : ClosedSubspaces B S hS (AlgebraicSpaces.fiberProduct B S hS p q).1) :
    (strictTransformPullback B S hS (closedSubspaceFirst B S hS p q Z) b).1 ⟶
      (strictTransformPullback B S hS (fiberProductFirst B S hS p q) b).1 :=
  pullback.lift (f := (fiberProductFirst B S hS p q).hom) (g := b.hom)
    (pullback.fst (closedSubspaceFirst B S hS p q Z).hom b.hom ≫ Z.1.ι)
    (pullback.snd (closedSubspaceFirst B S hS p q Z).hom b.hom)
    ((Category.assoc _ _ _).trans pullback.condition)

end Ambient

end AlgebraicGeometry.Space

end
