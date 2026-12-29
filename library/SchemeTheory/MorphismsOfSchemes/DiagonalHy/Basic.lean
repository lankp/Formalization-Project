/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DiagonalHy/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Locality.Hxy
public import SchemeTheory.MorphismsOfSchemes.DiagonalQuotientPresentation.Basic

/-!
# `hy` at the diagonal: the last sheaf-side hypothesis of [Stacks, Tag 08S2]

`DCAG.AlgebraicGeometry.F3.LeibnizDerivation.Affine` reduces
[Stacks, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2) to one statement,
`IsIso (DCAG.LeibnizDerivation.kaehlerToConormal f V U hUV)` for `U` and `V` affine, and
`StacksFrontier.AlgebraicGeometry.Locality.Diagonal` narrows what that needs to two statements:
`hy` at the diagonal, and the module-structure step. Its "What is not done" section says of the
first that it reduces to

> `DCAG.LeibnizDerivation.deltaAt f U b` being the comorphism of `i.coborderRange.ι` applied to
> `p₂^♯ b − p₁^♯ b`, which is `AlgebraicGeometry.Scheme.Hom.appLE_comp` bookkeeping on the two
> projections.

**That is correct, and this file carries it out.** `hy` is discharged here for an *arbitrary*
immersion from the one ambient identity, and that identity is proved at the diagonal.

## Main results

* `DCAG.DiagonalConormalKernel.appLE_coborderRange_delta`: **the bookkeeping identity.** The
  comorphism of `(pullback.diagonal f).coborderRange.ι` from the ambient chart to
  `DCAG.LeibnizDerivation.chart f U` carries `p₂^♯ b - p₁^♯ b` to
  `DCAG.LeibnizDerivation.deltaAt f U b`. It is two applications of
  `AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE`, one per projection.
* `DCAG.DiagonalConormalKernel.delta_mem_ker_diagAppLE`: **the ring-level membership.**
  `p₂^♯ b - p₁^♯ b` lies in `RingHom.ker (DCAG.DiagonalChart.diagAppLE f U).hom`, the ideal of
  the diagonal in the chart — immediate from `DCAG.DiagonalChart.fst_appLE_comp_diagAppLE` and
  `snd_appLE_comp_diagAppLE`, both of which are the identity. This names the element of the
  presentation ideal the generator formula is read at.

## Route

`hy` compares two elements of `Γ((i.coborderRange.ι ⁻¹ᵁ V).toScheme, ⊤)`. Both are
`AlgebraicGeometry.Scheme.Opens.topIso` images of ambient sections:

* the left by `image_restrictIdealSheafIso'_top`, which is
  `DCAG.Conormal.Generators.image_restrictIdealSectionTop` read at the `⊤` spelling that
  `hy` produces rather than through `zSec` at `i.coborderRange.ι ⁻¹ᵁ V` — the two differ by an
  `eqToHom`, and `DCAG.Conormal.Locality.restrictIdealSheafIso'_app_ι` is stated at an arbitrary
  open, so it is cheaper to redo than to transport;
* the right by `image_restrictIdealSectionTop` itself, followed by
  `topIso_inv_comp_isoOfLE_appTop`, which identifies the comorphism of
  `AlgebraicGeometry.Scheme.Opens.isoOfLE` on global sections with the `appLE` of the larger
  open's inclusion.

So the whole content of `hy` is the ambient identity, which at the diagonal is
`appLE_coborderRange_delta`.

## What is not done

* **No clause of [Stacks, Tag 08S2] or of [Stacks, Tag 01R3] is discharged, and no `stacks`
  attribute is attached.** Nothing here is an assertion of either tag.
* **The assembly is owed, and the obstruction is the INSTANTIATION, not the mathematics.** Feeding
  `hy_of_appLE_image` and `delta_mem_ker_diagAppLE` into
  `DCAG.ConormalLocality.conormalAffineSectionsIsoCotangent_apply_of_image` at the diagonal — with
  the presentation data of `DCAG.DiagonalPresentation.exists_diagonalPresentation_ker` and the
  section of `DCAG.ConormalLocality.exists_diagonalIdealSection_ambient` — is a single `refine`,
  and its *proof* goes through; what fails is elaborating the **statement**, which times out at
  `whnf` against the 200000-heartbeat default. Three spellings all time out
  identically: the presentation data existentially quantified, taken as parameters, and the
  isomorphism bound under an `∃` with only its module type written out.

  **The cause is not the statement's size.** The same generator formula stated
  at a *generic* immersion `i : Z ⟶ X` and a generic affine open `V : X.Opens` elaborates with no
  compiler option at all. What is expensive is substituting `i := pullback.diagonal f` and
  `V := DCAG.LeibnizDerivation.ambientChart f U`: the chart is an intersection of two pullback
  preimages and the diagonal is a limit cone, so typing the quotient generator as an element of the
  pushforward sections over the chart drives `whnf` through `getLimitCone`. **So the fix is to keep
  the generic statement and instantiate it only in an application, where the expected type guides
  unification** — not to golf the diagonal spelling, and not to raise the budget.

* **The module-structure step is untouched.** `conormalAffineSectionsIsoCotangent` is
  `Γ(X ×_S X, ambientChart f U)`-linear while `DCAG.LeibnizDerivation.kaehlerToConormal` lives in
  `ModuleCat Γ(X, U)`; `DCAG.LeibnizDerivation.surjective_diagRes_appTop` is the bridge and is
  proved.

## Overlap to be deduplicated

`hy` was derived independently and concurrently in an untracked scratch file of the
[Stacks, Tag 01R3] part (2) effort, as `DCAG.ConormalPullback.hy_of_names`, together with
counterparts of three of the four transport lemmas below. The two `hy` lemmas are not equivalent:
`hy_of_appLE_image` here takes only `V ≤ i.coborderRange` and **no presentation data**, so it holds
with no affineness hypothesis anywhere, while that one carries `hV`, `I`, `e` and `he`. Whichever
survives, the weaker hypotheses are the ones to keep.

## Two restated lemmas

`DCAG.Smooth.opens_ι_appLE_top`
(`library/SchemeTheory/MoreOnMorphisms/Smooth/LiftTorsor.lean:128`) and
`DCAG.AffineAlgebraEquivalence2.appLE_top_top`
(`library/SchemeTheory/MorphismsOfSchemes/AffineAlgebraEquivalence2/AffineOpenHom.lean:58`) are both
sorry-free and `public`, and **neither is reachable from the conormal development's import
level** — `Unknown identifier` on both. They are restated here with their own proofs rather than
re-derived; moving them up the import graph would delete these two declarations.

## Universe situation

A single universe `u`, as in the tagged statements.

## Vocabulary

No declaration of the tagged statements is restated; everything is stated over the
repository's own names.

## References

* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.DiagonalConormalKernel

variable {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens)

/-- The comorphism of the coborder inclusion carries the ambient difference to `deltaAt`. -/
theorem appLE_coborderRange_delta (b : Γ(X, U)) :
    ((pullback.diagonal f).coborderRange.ι.appLE
        (DCAG.LeibnizDerivation.ambientChart f U)
        (DCAG.LeibnizDerivation.chart f U)
        (DCAG.LeibnizDerivation.coborderRange_ι_preimage_ambientChart f U).ge).hom
      (((pullback.snd f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
          (DCAG.LeibnizDerivation.ambientChart_le_snd_preimage f U)).hom b -
        ((pullback.fst f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
          (DCAG.LeibnizDerivation.ambientChart_le_fst_preimage f U)).hom b) =
      DCAG.LeibnizDerivation.deltaAt f U b := by
  rw [map_sub, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  rfl

/-- **`p₂^♯ b - p₁^♯ b` lies in the ideal of the diagonal in the ambient chart.** Both projections
retract the diagonal, so `DCAG.DiagonalChart.diagAppLE` sends each lift of `b` back to `b` and
the difference to zero. This names the element of the presentation ideal that the generator
formula of [Stacks, Tag 08S2] is read at. -/
theorem delta_mem_ker_diagAppLE (b : Γ(X, U)) :
    ((pullback.snd f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
        (DCAG.LeibnizDerivation.ambientChart_le_snd_preimage f U)).hom b -
      ((pullback.fst f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
        (DCAG.LeibnizDerivation.ambientChart_le_fst_preimage f U)).hom b ∈
      RingHom.ker (DCAG.DiagonalChart.diagAppLE f U).hom := by
  rw [RingHom.mem_ker, map_sub, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    DCAG.DiagonalChart.snd_appLE_comp_diagAppLE,
    DCAG.DiagonalChart.fst_appLE_comp_diagAppLE, sub_self]

end DCAG.DiagonalConormalKernel

end
