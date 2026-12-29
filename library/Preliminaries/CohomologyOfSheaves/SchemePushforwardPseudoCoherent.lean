/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/SchemePushforwardPseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforwardPseudoCoherent
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The forward half of Stacks 09VA for a closed immersion of schemes

`AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_derivedPushforwardOXMod` is the forward
implication of Stacks 09VA for a morphism of ringed spaces whose underlying continuous map is a
closed embedding: if `E` is `m`-pseudo-coherent and `i_*𝒪_Z` is a pseudo-coherent `𝒪_X`-module,
then `Ri_*E` is `m`-pseudo-coherent. Stacks 09VC, 09VD and 09VE all consume that implication for
a closed immersion of *schemes*, and in the idiom
`AlgebraicGeometry.Scheme.Modules.IsPseudoCoherentFromAfterPushforward`: the proof of Stacks 09VD
factors a closed immersion `X ⟶ 𝔸ⁿ⁺¹_S` as `X ⟶ 𝔸ⁿ_V ⟶ 𝔸ⁿ⁺¹_S` and pushes the hypothesis
forward along the second factor, and the proof of Stacks 09VE does the same along
`T ⟶ 𝔸³ⁿ_S` for `T` the closed subscheme cut out by `∑ yᵢzᵢ - 1`.

This file supplies the restatement. The categories `AlgebraicGeometry.Scheme.Modules` and
`DCAG.StrictlyPerfect.OXMod` of the underlying ringed space are the same type with the same
abelian structure, so no transport is needed; see the implementation notes.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_pushforward_mapDerivedCategory`: the
  forward implication of Stacks 09VA for a closed immersion of schemes.
* `AlgebraicGeometry.Scheme.Modules.IsPseudoCoherentFromAfterPushforward.comp`: the step the
  proofs of Stacks 09VD and 09VE take — the local condition of Stacks 09UI at a closed immersion
  `i` implies it at `i ≫ k`, for any closed immersion `k` whose pushforward of the structure
  sheaf is pseudo-coherent.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules X` is a `def` for
`AlgebraicGeometry.SheafOfModules X.ringCatSheaf` carrying its own `Category` instance, and
`DCAG.StrictlyPerfect.OXMod X.toRingedSpace` is the same type again
(`DCAG.DerivedQCoh.oxMod_eq_sheafOfModules` is `rfl`). Typeclass synthesis does not cross that
boundary, because it unfolds at reducible transparency only. Nothing here needs it to: the proofs
below are `exact`/`rw` applications of the ringed-space results, and an application is elaborated
at default transparency, which does see through the two `def`s. In particular
`AlgebraicGeometry.Scheme.Modules.pushforward k` and
`DCAG.StrictlyPerfect.OXMod`-level `AlgebraicGeometry.RingedSpace.pushforwardOXMod` of
`k.toLRSHom.toShHom` are both `CategoryTheory.SheafOfModules.pushforward` of the same morphism of
sheaves of rings, so `(pushforward k).mapDerivedCategory` *is* the `Ri_*` of the ringed-space
development and no comparison isomorphism is needed. The hypothesis on `k_*𝒪` is accordingly
stated at the scheme-level spelling `(pushforward k).obj (SheafOfModules.unit _)`, which is the
spelling `AlgebraicGeometry.Scheme.Modules.epi_unitToPushforwardObjUnit` uses, and is accepted
where the ringed-space `AlgebraicGeometry.RingedSpace.pushforwardStructureModule` is expected.

What Stacks 09VC still waits on is therefore exactly two things, and
`isPseudoCoherentFrom_some_iff_forall_of_reflect_fin` names both. The first is the reverse
implication of Stacks 09VA. The second is the side condition of Stacks 09VA at a closed immersion
`p : 𝔸ᵃ_S ⟶ 𝔸ᵇ_S`, namely that `p_*𝒪` is a pseudo-coherent sheaf of modules. The *module-level*
form of that side condition is
`PseudoCoherence.isModulePseudoCoherentFrom_mvPolynomial_of_surjective`; what is missing between
the two is the easy half of Stacks 08E7, that a pseudo-coherent complex of `A`-modules gives a
pseudo-coherent object of `D(𝒪_{Spec A})`. The degree-zero case of the sheaf-level statement holds
for *every* closed immersion of schemes and needs no algebra at all — it is
`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_singleFunctor_unit_zero`,
whose argument is that `𝒪 ⟶ p_*𝒪` is an epimorphism — but the side condition of Stacks 09VA asks
for every degree, and in negative degrees it is a genuine finiteness condition on `p`.

The derived categories are the ones provided by `CategoryTheory.HasDerivedCategory.standard`,
which is made a local instance; there is no global instance, so a user of these results makes the
same declaration.

## References

* [The Stacks Project, Lemma 20.49.2 (09VA)](https://stacks.math.columbia.edu/tag/09VA)
* [The Stacks Project, Lemma 36.61.2 (09VC)](https://stacks.math.columbia.edu/tag/09VC)
* [The Stacks Project, Lemma 36.61.4 (09VD)](https://stacks.math.columbia.edu/tag/09VD)
* [The Stacks Project, Lemma 36.61.5 (09VE)](https://stacks.math.columbia.edu/tag/09VE)
* [The Stacks Project, Lemma 36.17.1 (08E7)](https://stacks.math.columbia.edu/tag/08E7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

/-- **The forward half of Stacks 09VA for a closed immersion of schemes.** Let `k : Y ⟶ Z` be a
closed immersion of schemes such that `k_*𝒪_Y` is a pseudo-coherent sheaf of `𝒪_Z`-modules. Then
`k_*` carries an `m`-pseudo-coherent object of `D(𝒪_Y)` to an `m`-pseudo-coherent object of
`D(𝒪_Z)`.

This is `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_derivedPushforwardOXMod` applied to
the morphism of ringed spaces underlying `k`, whose underlying continuous map is a closed
embedding by `DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom`. No comparison isomorphism
intervenes: `k_*` on derived categories is the same functor in both developments. -/
@[sga "6 III 1.1.1" "Necessity clause", sga "6 III 2.5" "special case"]
public theorem isPseudoCoherentFrom_pushforward_mapDerivedCategory {Y Z : Scheme.{u}} (k : Y ⟶ Z)
    [IsClosedImmersion k]
    (hO : RingedSpace.IsPseudoCoherent (X := Z.toRingedSpace)
      ((DerivedCategory.singleFunctor Z.Modules 0).obj
        ((pushforward k).obj (SheafOfModules.unit Y.ringCatSheaf))))
    (m : ℤ) (A : DerivedCategory Y.Modules)
    (hA : RingedSpace.IsPseudoCoherentFrom (X := Y.toRingedSpace) A m) :
    RingedSpace.IsPseudoCoherentFrom (X := Z.toRingedSpace)
      ((pushforward k).mapDerivedCategory.obj A) m :=
  RingedSpace.isPseudoCoherentFrom_derivedPushforwardOXMod k.toLRSHom.toShHom
    (DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom k) hO m A hA

/-- **Pushing the local condition of Stacks 09UI forward along a further closed immersion.** Let
`i : X ⟶ Y` and `k : Y ⟶ Z` be closed immersions of schemes with `k_*𝒪_Y` a pseudo-coherent sheaf
of `𝒪_Z`-modules. If `Ri_*E` is `m`-pseudo-coherent on `Y`, then `R(i ≫ k)_*E` is
`m`-pseudo-coherent on `Z`.

This is the step both Stacks 09VD and Stacks 09VE take: a closed immersion of `X` into an affine
space over a *standard open* of the base, resp. into the closed subscheme of an affine space cut
out by `∑ yᵢzᵢ - 1`, is composed with a closed immersion of that target into an affine space over
the base itself, and the hypothesis is carried along by Stacks 09VA.

The two pushforwards are related by
`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_comp_iff`, which identifies
the local condition at `i ≫ k` with pseudo-coherence of the iterated pushforward. -/
public theorem IsPseudoCoherentFromAfterPushforward.comp {X Y Z : Scheme.{u}} (i : X ⟶ Y)
    (k : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion k]
    (hO : RingedSpace.IsPseudoCoherent (X := Z.toRingedSpace)
      ((DerivedCategory.singleFunctor Z.Modules 0).obj
        ((pushforward k).obj (SheafOfModules.unit Y.ringCatSheaf))))
    {E : DerivedCategory X.Modules} {m : ℤ}
    (h : IsPseudoCoherentFromAfterPushforward i E m) :
    IsPseudoCoherentFromAfterPushforward (i ≫ k) E m := by
  rw [isPseudoCoherentFromAfterPushforward_comp_iff]
  exact isPseudoCoherentFrom_pushforward_mapDerivedCategory k hO m _
    ((isPseudoCoherentFromAfterPushforward_iff i E m).mp h)

end AlgebraicGeometry.Scheme.Modules

end
