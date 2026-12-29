/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/UniformHigherDirectImageVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.HigherPushforwardQuasicoherentReduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import Preliminaries.Tags.StacksAttribute

/-!
# A base-change-uniform vanishing bound for the higher direct images

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces over a
scheme `S`.  [Stacks, Tag 073G] asserts that there is a single integer `n(X → Y)`, depending on
`f` alone, such that for *every* algebraic space `Y'`, *every* morphism `Y' ⟶ Y` and *every*
quasi-coherent module `𝓕'` on `X' = Y' ×_Y X` the higher direct images `R^i f'_*𝓕'` vanish for
`i ≥ n(X → Y)`.  The order of the quantifiers is the whole content: the bound is chosen before
the base change and before the coefficient module.

This file proves the step of the source's argument which is responsible for that uniformity in
`Y'`: **the bound for an arbitrary base follows, with the same bound, from the bound for bases
that are schemes.**  A module on the small étale site of `Y'` is zero as soon as its restriction
to every étale scheme chart `V'` of `Y'` is zero, and over such a chart the restriction of
`R^i f'_*𝓕'` is the degree-`i` higher direct image along the base change of `f` to `V'` — a base
change of `f` whose base `V'` *is* a scheme.  So one application of the scheme-base case, at a
chart of `Y'` rather than at `Y'` itself, discharges the arbitrary-base case; and since the
chart varies while the bound does not, the uniformity over `Y'` is genuinely produced here and
not assumed.

## Main definitions

* `AlgebraicGeometry.Space.IsRepresentableSpace`: an algebraic space over `S` is representable,
  that is, *is a scheme*, when its presheaf is isomorphic to a representable presheaf of the big
  fppf site.

## Main results

[Stacks, Tag 073G] itself is
`AlgebraicGeometry.Space.exists_forall_isZero_rightDerived_modulePushforward_of_qcqs` of
`CohomologyOfAlgebraicSpaces/Spaces/HigherDirectImageUniformBound.lean`, proved there by a
different route; the statements of this file record the source's step (2).

## Implementation notes

**Which half of the source's proof is here, and which is carried.**  The source argues in four
steps: (1) replace `Y` by an affine scheme `V` surjective étale over it, by [Stacks, Tag 03H6],
using the base-change compatibility [Stacks, Tag 03LX]; (2) reduce the quantifier over `Y'` to
affine schemes `Y'`; (3) for such a `Y'` deduce `R^i f'_*𝓕' = 0` from `H^i(X', 𝓕') = 0`, by the
quasi-coherence of the higher direct images [Stacks, Tag 0720] and the identification
`H^i(X', 𝓕') = H^0(Y', R^i f'_*𝓕')` of [Stacks, Tag 0733]; and (4) produce the bound itself from
the choices of [Stacks, Tag 072C], which base-change.  What is proved here is step (2), and in a
form that makes step (1) unnecessary: étale scheme charts of `Y'` are a detecting family for the
zero module (`AlgebraicGeometry.Space.isZero_iff_forall_isZero_etaleModulePullback_chartToSpace`),
so no surjective étale cover of `Y` has to be chosen and [Stacks, Tag 03H6] is not used.  Steps
(3) and (4) — everything that produces a number — are the hypothesis
`AlgebraicGeometry.Space.SchemeBaseUniformVanishing` of this file.  That hypothesis holds for
every quasi-compact and quasi-separated `f` with `Y` quasi-compact: it is a special case of
`AlgebraicGeometry.Space.exists_forall_isZero_rightDerived_modulePushforward_of_qcqs`, which
proves [Stacks, Tag 073G] along the induction principle of [Stacks, Tag 08GP] instead of
through [Stacks, Tag 072C], [Stacks, Tag 0720] and [Stacks, Tag 0733].

**The reduction is to schemes, not to affine schemes.**  The source reduces to an affine base;
the detecting family used here is all étale scheme charts, so the hypothesis carried below is
the case of a base that is any scheme.  That is a *stronger* hypothesis than the source's affine
case, and the gap — the passage from a scheme base to an affine one, which is Zariski-local on
the base — is not bridged here.

**`h03F3`.**  The identification of `(R^i f'_*𝓕')|_{V'}` with the higher direct image along the
base change of `f'` to `V'` is the higher-direct-image clause of [Stacks, Tag 03LX], which this
development has as `AlgebraicGeometry.Space.moduleHigherPushforwardEtaleBaseChangeIso`.  For a
chart base change along a non-representable `f'` the top arrow `V' ×_{Y'} X' ⟶ X'` is an étale
morphism of algebraic spaces and not the structure morphism of a scheme chart, so the
injective-preservation half of [Stacks, Tag 03F3], part (1), is needed for an arbitrary étale
morphism rather than in the chart form
`AlgebraicGeometry.Space.preservesInjectiveObjects_etaleModulePullback_chartToSpace`.  It is a
hypothesis `h03F3` of the statements below, in the form of a statement about every étale
morphism of algebraic spaces over `S`; it is proved as
`AlgebraicGeometry.Space.preservesInjectiveObjects_etaleModulePullback` (supplied in
`StacksFrontier/AlgebraicGeometry/Spaces/UniformHigherDirectImageVanishingEtalePullback.lean`), and
the form of the clause that consumes it is
`AlgebraicGeometry.Space.moduleHigherPushforwardEtaleBaseChangeIso_of_preservesInjectives`.

**Quasi-compactness of `Y` is not assumed.**  Hypothesis (2) of the source is used only in its
step (1), to choose the affine étale cover `V ⟶ Y`; the reduction proved here does not choose
one, so `IsQuasiCompactSpace` for `Y` is absent from the statements below.  Dropping a hypothesis
strengthens them.  Quasi-compactness and quasi-separatedness of `f`, hypothesis (1) of the
source, *are* assumed, and are used: they are what makes the base-changed morphism
`V' ×_{Y'} X' ⟶ V'` quasi-compact and quasi-separated, which is how `hscheme` is allowed to
demand those two properties of the base change it is applied to, and so is weaker than it would
otherwise be.

**Degrees.**  `R^i f'_*` is Mathlib's `CategoryTheory.Functor.rightDerived`, indexed by `ℕ`;
negative degrees do not occur, so an `ℕ`-indexed bound is the source's integer bound.  Vanishing
is the categorical predicate `IsZero`, and quasi-coherence is
`SheafOfModules.IsQuasicoherentOnSite`, that is [Stacks, Tag 03DL], part (6), on the small étale
site.

## References

* [Stacks Project, Tag 073G](https://stacks.math.columbia.edu/tag/073G)
* [Stacks Project, Tag 072C](https://stacks.math.columbia.edu/tag/072C)
* [Stacks Project, Tag 072B](https://stacks.math.columbia.edu/tag/072B)
* [Stacks Project, Tag 0733](https://stacks.math.columbia.edu/tag/0733)
* [Stacks Project, Tag 0720](https://stacks.math.columbia.edu/tag/0720)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 03F3](https://stacks.math.columbia.edu/tag/03F3)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
* [Stacks Project, Tag 03HF](https://stacks.math.columbia.edu/tag/03HF)
* [Stacks Project, Tag 03KL](https://stacks.math.columbia.edu/tag/03KL)
* [Stacks Project, Tag 025Z](https://stacks.math.columbia.edu/tag/025Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Representable algebraic spaces -/

/-- An algebraic space over `S` is **representable**, that is, *is a scheme*, when its presheaf
is isomorphic to the presheaf represented by an object of the big fppf site over `S`.

Every such presheaf is an algebraic space, by [Stacks, Tag 025Z]; the condition is stated up to
isomorphism because being a scheme is invariant under isomorphism of algebraic spaces. -/
def IsRepresentableSpace (Y : AlgebraicSpaces B S hS) : Prop :=
  ∃ T : BigFppfOver B S hS, Nonempty (Y.1 ≅ yoneda.obj T)

end AlgebraicGeometry.Space

end
