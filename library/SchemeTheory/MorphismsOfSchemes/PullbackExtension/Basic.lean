/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackExtension/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorLargePowersReduction
public import SchemeTheory.PropertiesOfSchemes.SectionExtensionNoAmple.Pullback

/-!
# [Stacks, Tag 01PW] for the pullback of an ample module, with no ampleness of the pullback

`library/SchemeTheory/PropertiesOfSchemes/AmplePullback/TensorLargePowersReduction.lean` reduces
part (1) of
[Stacks, Tag 0892] — and through it part (2) of [Stacks, Tag 087S] — to one pointwise datum,
`DCAG.AmplePullbackPart1.EventualAffineDatum`, and states under "The one missing input,
precisely" exactly what producing that datum needs:

> for `X` quasi-compact and quasi-separated, `N` invertible, `σ` a global section of `N ^⊗ m`
> with `m ≥ 1`, `F` invertible, and `s` a section of `F` over `X_σ`, there are `e ≥ 1` and
> `s' : Γ(F ⊗ N ^⊗ (m e), ⊤)` with `s'|_{X_σ} = s ⊗ (σ ^ e)|_{X_σ}`

with `N = f^* M`, and records that "dropping the ampleness of `N` is the genuine content of Tag
01PW that the repository does not have".

**That input is available, and this file instantiates it at `N = f^* M`.** The statement above is
`DCAG.SectionExtensionNoAmple.exists_tensorPow_tensorSection_of_hasPointwiseNonvanishing`,
which replaces ampleness of the twisting module by
`DCAG.SectionExtensionNoAmple.HasPointwiseNonvanishing` — and that hypothesis holds for the
pullback of an ample module along an **arbitrary** morphism, by
`DCAG.SectionExtensionNoAmple.hasPointwiseNonvanishing_pullbackModule_of_isAmple`, with no
ampleness of the pullback anywhere. Only the two topological hypotheses on `X` have to be
supplied; see below.

## The quasi-separatedness hypothesis

`AmplePullbackPart1/Basic.lean` supplies `CompactSpace X` from the hypotheses of the statement
(`DCAG.AmplePullbackPart1.compactSpace_of_isAmple`) and then says of the other, under "Where
quasi-separatedness of `X` itself still stops", that assembling `QuasiSeparatedSpace X` from the
two halves it has is

> blocked by tooling, not by mathematics … `AlgebraicGeometry.IsZariskiLocalAtTarget
> @QuasiSeparated` is not synthesizable either, for the same reason. So the last step is one
> `set_option` away and is left undone deliberately.

**No `set_option` is needed.** The instance that does not synthesize here is
`AlgebraicGeometry.HasAffineProperty @QuasiSeparated (fun X _ _ _ ↦ QuasiSeparatedSpace X)`, and
it becomes `inferInstance` under

    attribute [local implicit_reducible] CategoryTheory.MorphismProperty
      AlgebraicGeometry.AffineTargetMorphismProperty

which is an attribute, not a compiler option. With the attribute out
of scope the instance fails with *"failed to synthesize instance of type class
`HasAffineProperty @QuasiSeparated fun X x x_1 x_2 ↦ QuasiSeparatedSpace ↥X`"*; with it in scope
`inferInstance` closes it. So `DCAG.AmpleQuasiSeparated.quasiSeparated_of_isRelativelyAmple`
is the affine-local characterisation applied directly, in four lines, and
`quasiSeparatedSpace_of_isRelativelyAmple` is the composition of the two halves.

The two halves it composes are the ones that file already identified: `S` is quasi-separated by
`DCAG.AmplePullbackPart1.quasiSeparatedSpace_of_isAmple` applied to `M`, and `f⁻¹(V)` is
quasi-separated for every affine open `V` of `S` by the same lemma applied to the restriction of
`L`, which relative ampleness ([Stacks, Tag 01VH], `DCAG.RelativeAmple.IsRelativelyAmple`)
asserts is ample. Nothing new is proved about either half.

## Main results

* `DCAG.AmpleQuasiSeparated.quasiSeparated_of_isRelativelyAmple`: **a morphism carrying a
  relatively ample invertible module is quasi-separated.** The preimage of every affine open of
  the base carries an ample module, hence is a quasi-separated space, and quasi-separatedness of
  a morphism is affine-local on the target.
* `DCAG.AmpleQuasiSeparated.quasiSeparatedSpace_of_isRelativelyAmple`: **the source of a
  morphism with a relatively ample module over a base with an ample module is a quasi-separated
  space** — the step `AmplePullbackPart1/Basic.lean` records as left undone.

## What is still owed for part (1) of [Stacks, Tag 0892], and therefore for Tag 087S part (2)

`DCAG.AmplePullbackPart1.EventualAffineDatum` is **not** proved here, so neither
`DCAG.Tag087SAmpleRoute.EventualAffineDatumUniform` nor part (2) of Tag 087S moves. What
remains between this file and that datum is exactly the two bookkeeping points
`AmplePullbackPart1/Basic.lean` lists beside Tag 01PW under "What is not done", and they are
about *non-global* sections rather than about Tag 01PW:

1. the nonvanishing open of a section of a module over an open subscheme, and its compatibility
   with restriction along the open immersion — `DCAG.Ample.nonvanishingLocus` is defined for
   global sections only, as `AmplePullbackPart1/Restriction.lean` records under "What this does
   *not* give", so the affine open that ampleness of `U.ι^* L` produces on `U.toScheme` cannot
   yet be compared with the nonvanishing open of the section of `L ^⊗ n` over `U` that
   `DCAG.AmplePullbackPart1.sectionOfRestrictGlobalSection` builds from it;
2. the `m`-th power of such a section, which is what removes the divisibility condition the
   source's own proof carries.

The global analogues of both are in the library (`DCAG.SectionProduct.nonvanishingOpen_mul`,
`DCAG.NonvanishingPullback.preimage_nonvanishingLocus`). Note also that the final section of
the intended argument is `τ ⊗ σ ^ b` with `b ≥ 1` and not `τ` itself: Tag 01PW pins `τ` only on
`X_σ`, so `X_τ` need not lie inside `X_σ`, and it is the factor `σ ^ b` that cuts the
nonvanishing open down to the affine `V` off `X_σ`.

## No tag is attached

Neither label of [Stacks, Tag 087S] is closed by this file and no 087S attribute is attached
anywhere in it. Both are proved elsewhere, as
`AlgebraicGeometry.isHQuasiProjective_of_isQuasiProjective` (part (2)) and
`AlgebraicGeometry.isProjectiveMorphism_of_isProjective` (part (1)), in
`library/SchemeTheory/MorphismsOfSchemes/Projective/QuasiProjectiveOverAmpleBase.lean`. The route
of `DCAG.Tag087SAmpleRoute.isHQuasiProjective_of_isQuasiProjective_of_isAmple` takes
`DCAG.Tag087SAmpleRoute.EventualAffineDatumUniform` and
`DCAG.VeryAmplePowersUniformDegree.ImmersionTwistGapUniform` as arguments (the second holds,
as `DCAG.VeryAmplePowersUniformDegree.immersionTwistGapUniform`), and this file removes
neither.

No label of [Stacks, Tag 0892] or [Stacks, Tag 01PW] is closed either. Part (2) of Tag 0892 is
already tagged elsewhere (`../SectionRatioNoAmple/Pullback.lean`); part (1) still stands on the
datum above. Tag 01PW has four labels and
`DCAG.AmpleQuasiSeparated.exists_tensorPow_tensorSection_pullbackModule` is one of them
specialised to a particular twisting module, so it earns nothing there.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
* [Stacks Project, Tag 087S](https://stacks.math.columbia.edu/tag/087S)
* [Stacks Project, Tag 01VH](https://stacks.math.columbia.edu/tag/01VH)
* [Stacks Project, Tag 01PY](https://stacks.math.columbia.edu/tag/01PY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.AmpleTheory
open DCAG.SectionExtensionNoAmple
open DCAG.SectionExtension (resTop)
open DCAG.SectionTensorFormula (tensorSection)

universe u

namespace DCAG.AmpleQuasiSeparated

variable {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules) (M : S.Modules)
  [IsInvertibleModule X L] [IsInvertibleModule S M]

/-! ### Quasi-separatedness, the hypothesis of Tag 01PW that was recorded as blocked -/

section QuasiSeparated

attribute [local implicit_reducible] CategoryTheory.MorphismProperty
  AlgebraicGeometry.AffineTargetMorphismProperty

/-- **A morphism carrying a relatively ample invertible module is quasi-separated.**

Relative ampleness ([Stacks, Tag 01VH]) says that the restriction of `L` to `f⁻¹(V)` is ample for
every affine open `V` of `S`, and a scheme carrying an ample invertible module is a
quasi-separated space (`DCAG.AmplePullbackPart1.quasiSeparatedSpace_of_isAmple`, the first
paragraph of the proof of [Stacks, Tag 01PY]). Quasi-separatedness of a morphism is affine-local
on the target, so the two fit together with nothing in between.

The affine-local step is `AlgebraicGeometry.HasAffineProperty.of_iSup_eq_top` at the instance
`HasAffineProperty @QuasiSeparated (fun X _ _ _ ↦ QuasiSeparatedSpace X)`, over the family of
*all* affine opens of `S`, whose supremum is `⊤` by
`AlgebraicGeometry.iSup_affineOpens_eq_top`. That instance does not synthesize at this pin, which
is what `library/SchemeTheory/PropertiesOfSchemes/AmplePullback/TensorLargePowersReduction.lean`
records as leaving this
composition "one `set_option` away"; the local `implicit_reducible` attribute above makes it
`inferInstance`, and no compiler option is used. -/
theorem quasiSeparated_of_isRelativelyAmple (hL : DCAG.RelativeAmple.IsRelativelyAmple f L) :
    QuasiSeparated f := by
  refine HasAffineProperty.of_iSup_eq_top (P := @QuasiSeparated)
    (fun V : S.affineOpens => V) (iSup_affineOpens_eq_top S) ?_
  intro V
  exact DCAG.AmplePullbackPart1.quasiSeparatedSpace_of_isAmple _
    (hL.isAmple_preimage f L V.1 V.2)

/-- **The source of a morphism carrying a relatively ample module over a base carrying an ample
module is a quasi-separated space.**

This is the composition
`library/SchemeTheory/PropertiesOfSchemes/AmplePullback/TensorLargePowersReduction.lean` names
and leaves undone: `S` is quasi-separated by
`DCAG.AmplePullbackPart1.quasiSeparatedSpace_of_isAmple` applied to `M`, `f` is quasi-separated
by `DCAG.AmpleQuasiSeparated.quasiSeparated_of_isRelativelyAmple`, and
`AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated` concludes.

Together with `DCAG.AmplePullbackPart1.compactSpace_of_isAmple` this is the whole hypothesis of
[Stacks, Tag 01PW] on `X`, available from the hypotheses of part (2) of [Stacks, Tag 087S] with
nothing added. -/
theorem quasiSeparatedSpace_of_isRelativelyAmple
    (hL : DCAG.RelativeAmple.IsRelativelyAmple f L) (hM : IsAmple S M) :
    QuasiSeparatedSpace X :=
  let : QuasiSeparatedSpace S := DCAG.AmplePullbackPart1.quasiSeparatedSpace_of_isAmple M hM
  let : QuasiSeparated f := quasiSeparated_of_isRelativelyAmple f L hL
  quasiSeparatedSpace_of_quasiSeparated f

end QuasiSeparated

end DCAG.AmpleQuasiSeparated

end
