/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.RestrictPseudoCoherent
public import Preliminaries.CohomologyOfSheaves.SchemePushforwardPseudoCoherent
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback

/-!
# Restricting the target of a closed immersion, and the second paragraph of Stacks 09VD

Let `i : Z ⟶ Y` be a closed immersion of schemes, let `W` be an open subscheme of `Y` and write
`V = i⁻¹W`. If the derived pushforward `Ri_*E` is `m`-pseudo-coherent on `Y`, then the derived
pushforward of `E|_V` along the restricted closed immersion `i|_W : V ⟶ W` is `m`-pseudo-coherent
on `W`: pseudo-coherence is local, and `(Ri_*E)|_W` is `R(i|_W)_*(E|_V)`.

Both halves of that sentence are already in the library. What this file supplies is the passage
between the two vocabularies they are written in. The identification
`AlgebraicGeometry.RingedSpace.derivedRestrictPushforwardObjIso` and the locality statement
`AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_derivedRestrictModules` are about a *ringed
space* `Y`, its open subspace `Y|_W`, the restriction functor
`AlgebraicGeometry.RingedSpace.restrictModules` and the restricted morphism
`AlgebraicGeometry.RingedSpace.restrictHom`; the local condition of Stacks 09UI is about a
*scheme* `Y`, the open subscheme `W.toScheme`, Mathlib's
`AlgebraicGeometry.Scheme.Modules.restrictFunctor` along `W.ι` and Mathlib's
`AlgebraicGeometry.morphismRestrict`. The two restriction functors and the two restricted
morphisms agree, but neither agreement is syntactic, and neither can be installed by typeclass
synthesis; see the implementation notes.

With the crossing available, **the second paragraph of the proof of Stacks 09VD** is a two-step
argument and is proved here. Its first paragraph is
`AlgebraicGeometry.Scheme.Modules.exists_isPseudoCoherentFromAfterPushforward_of_affineOpen`, and
the two compose to Stacks 09VD at the standard opens its own proof produces.

## Main definitions

* `AlgebraicGeometry.RingedSpace.derivedRestrictModulesIsoRestrictFunctor`: the crossing on
  derived categories, `(·)|_U ≅ (·)|_{U.ι}`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsPseudoCoherentFromAfterPushforward.morphismRestrict`: the
  local condition of Stacks 09UI at a closed immersion `i : Z ⟶ Y` implies it at the restriction
  `i|_W : i⁻¹W ⟶ W` for the restricted object. This is the step the second paragraph of
  Stacks 09VD takes, and it uses no pseudo-coherence theory beyond locality of the predicate.

## Implementation notes

**The crossing, and why it needs its instances written out.** `Scheme.Modules Y` is a `def` for
`SheafOfModules Y.ringCatSheaf` carrying its own `Category` instance, and
`DCAG.StrictlyPerfect.OXMod Y.toRingedSpace` is the same type a third time; the three agree
definitionally but not reducibly, so typeclass synthesis does not cross between them. Here the
wall is met in *both* directions at once, because
`AlgebraicGeometry.RingedSpace.restrictModulesIsoRestrictFunctor` is an isomorphism *between* a
functor stated in the ringed-space idiom and one stated in Mathlib's, so whichever ambient
spelling the elaborator picks for the target category, the three exactness instances of the other
functor are not found. Pinning the spelling and supplying all six instances as terms —
`AlgebraicGeometry.RingedSpace.restrictModules_additive` and its two companions on one side, and
on the other `AlgebraicGeometry.Scheme.Modules.restrictFunctor_additive` together with two
instances obtained by `have ... := inferInstance` where the functor's own spelling is still in
force — elaborates in about two seconds: a term ascription is checked at default transparency,
which does see through the `def`s.

**The restricted morphism.** `AlgebraicGeometry.RingedSpace.restrictHom` and Mathlib's
`AlgebraicGeometry.morphismRestrict` are equal but not definitionally so, and
`AlgebraicGeometry.RingedSpace.derivedPushforwardOXMod` takes the closed-embedding hypothesis as
an argument, so the equation cannot be rewritten under it — the motive is not type correct.
`AlgebraicGeometry.RingedSpace.IsPseudoCoherentFrom.derivedPushforwardOXMod_congr` takes the two
morphisms and their equation as separate arguments and substitutes, after which the two
closed-embedding hypotheses are proofs of one proposition and so interchangeable.

**What is conditional and what is not.** The crossing and
`IsPseudoCoherentFromAfterPushforward.morphismRestrict` are unconditional. The two
`exists_...` results carry the side condition of Stacks 09VA — that the pushforward of the
structure sheaf along the closed immersion in question is a pseudo-coherent module — exactly as
the first paragraph of Stacks 09VD does, and for the same reason: Stacks 09VA is applied
to a closed immersion of the intermediate scheme into an affine space over the base. The
intermediate scheme here is a standard open `D(g')` of an affine space over the base, so the
hypothesis is asked for at those schemes only. Its algebraic content is
`PseudoCoherence.isModulePseudoCoherentFrom_mvPolynomial_of_surjective` together with the
*module-to-sheaf* half of Stacks 08E7, which is proved as
`DCAG.AffineTilde.isPseudoCoherent_tildeComplex`; what is missing between the two is the
identification of the pushforward of a structure sheaf along a closed immersion of affine schemes
with the sheaf associated to the target ring viewed as a module over the source, for which
`AlgebraicGeometry.pushforwardTildeIso` (Stacks 01I9) is the bridge.

No `stacks` attribute is placed here. Stacks 09VD quantifies over an arbitrary affine open `U` of
`X`, while its own proof — and the two results below — produce the conclusion for a *standard*
open; deducing the statement at an arbitrary affine open from the standard-open case is Stacks
09VE, whose remaining direction is not available (see the references in
`library/SchemeTheory/MoreOnMorphisms/PseudoCoherent/AffinePairs.lean`).

The derived categories are the ones provided by `CategoryTheory.HasDerivedCategory.standard`,
which is made a local instance; there is no global instance, so a user of these results makes the
same declaration.

## References

* [The Stacks Project, Lemma 36.61.4 (09VD)](https://stacks.math.columbia.edu/tag/09VD)
* [The Stacks Project, Lemma 36.61.2 (09VC)](https://stacks.math.columbia.edu/tag/09VC)
* [The Stacks Project, Lemma 36.60.9 (09VA)](https://stacks.math.columbia.edu/tag/09VA)
* [The Stacks Project, Lemma 36.61.5 (09VE)](https://stacks.math.columbia.edu/tag/09VE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open scoped AlgebraicGeometry

universe d u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSpace

/-! ### The two vocabularies of restriction -/

/-- **The restriction of a morphism of schemes to an open subscheme of the target, in the two
vocabularies.** `AlgebraicGeometry.RingedSpace.restrictHom` of the underlying morphism of ringed
spaces is the underlying morphism of ringed spaces of Mathlib's
`AlgebraicGeometry.morphismRestrict`.

Both become the same morphism after composing with the open immersion `ι_W`, by
`AlgebraicGeometry.RingedSpace.restrictHom_comp_ofRestrict` and
`AlgebraicGeometry.morphismRestrict_ι`, and `ι_W` is a monomorphism of ringed spaces; cancelling
it proves the identity.

This duplicates `AlgebraicGeometry.RingedSpace.restrictHom_eq_morphismRestrict` in
`library/SchemeTheory/MorphismsOfSchemes/Conormal/AffineSections.lean`, and is kept private here
rather
than imported: that file sits at the top of the conormal development, and importing it into the
pseudo-coherence line to reach a four-line bridge would invert the dependency between two
unrelated chapters. Flagged for a repository-tier deduplication pass. -/
public theorem restrictHom_eq_morphismRestrict' {Z X : Scheme.{u}} (f : Z ⟶ X) (W : X.Opens) :
    restrictHom f.toLRSHom.toShHom W = (f ∣_ W).toLRSHom.toShHom := by
  refine (cancel_mono (X.toLocallyRingedSpace.toRingedSpace.ofRestrict W.isOpenEmbedding)).1 ?_
  rw [restrictHom_comp_ofRestrict]
  exact (congrArg (fun g : (f ⁻¹ᵁ W).toScheme ⟶ X => g.toLRSHom.toShHom)
    (morphismRestrict_ι f W)).symm

/-- **Restriction to an open subscheme on derived categories, in the two vocabularies.** The
functor induced on derived categories by the ringed-space restriction
`AlgebraicGeometry.RingedSpace.restrictModules` — which is
`AlgebraicGeometry.RingedSpace.derivedRestrictModules` — is the one induced by Mathlib's
restriction along the open immersion `U.ι`.

The module-level identification is
`AlgebraicGeometry.RingedSpace.restrictModulesIsoRestrictFunctor`; this carries it to derived
categories through `CategoryTheory.Functor.mapDerivedCategoryCongr`. All six exactness instances
are supplied as terms: the two functors live in two definitionally but not reducibly equal
spellings of one category, so whichever spelling is in force, synthesis fails for the other
functor. -/
public def derivedRestrictModulesIsoRestrictFunctor (Z : Scheme.{u}) (U : Z.Opens) :
    derivedRestrictModules Z.toRingedSpace U ≅
      (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory :=
  have hL : PreservesFiniteLimits (Scheme.Modules.restrictFunctor U.ι) := inferInstance
  have hC : PreservesFiniteColimits (Scheme.Modules.restrictFunctor U.ι) := inferInstance
  @Functor.mapDerivedCategoryCongr _ _ _ _ _ _ _ _ _ _
    (restrictModules_additive Z.toRingedSpace U)
    (restrictModules_preservesFiniteLimits Z.toRingedSpace U)
    (restrictModules_preservesFiniteColimits Z.toRingedSpace U)
    (Scheme.Modules.restrictFunctor_additive U.ι) hL hC
    (restrictModulesIsoRestrictFunctor Z U)

/-- Sheaf-level `m`-pseudo-coherence of a derived pushforward is transported along an equality of
the morphism pushed forward along.

`AlgebraicGeometry.RingedSpace.derivedPushforwardOXMod` takes the closed-embedding hypothesis as
an explicit argument, so an equation between morphisms cannot be rewritten inside it: the motive
is not type correct. Taking the two morphisms and the equation as separate arguments and
substituting avoids that, and the two hypotheses are then proofs of one proposition. -/
public theorem IsPseudoCoherentFrom.derivedPushforwardOXMod_congr {Z X : RingedSpace.{u, u}}
    [HasDerivedCategory.{d} (OXMod.{u, u} Z)] [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (k k' : Z ⟶ X) (e : k = k') (hk : Topology.IsClosedEmbedding k.hom.base)
    (hk' : Topology.IsClosedEmbedding k'.hom.base) (A : DerivedCategory (OXMod.{u, u} Z)) (m : ℤ)
    (h : IsPseudoCoherentFrom ((derivedPushforwardOXMod k hk).obj A) m) :
    IsPseudoCoherentFrom ((derivedPushforwardOXMod k' hk').obj A) m := by
  subst e
  exact h

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance] HasDerivedCategory.standard

/-! ### Restricting the target of a closed immersion -/

/-- **The local condition of Stacks 09UI restricts to an open subscheme of the target.** Let
`i : Z ⟶ Y` be a closed immersion of schemes and let `W` be an open subscheme of `Y`. If the
derived pushforward of `E` along `i` is `m`-pseudo-coherent on `Y`, then the derived pushforward
of `E|_{i⁻¹W}` along the restricted closed immersion `i|_W : i⁻¹W ⟶ W` is `m`-pseudo-coherent
on `W`.

This is the step the second paragraph of Stacks 09VD takes, and it uses no pseudo-coherence theory
beyond locality: `(Ri_*E)|_W` is `m`-pseudo-coherent because `Ri_*E` is
(`AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_derivedRestrictModules`), and it is
isomorphic to `R(i|_W)_*(E|_{i⁻¹W})`
(`AlgebraicGeometry.RingedSpace.derivedRestrictPushforwardObjIso`). Neither half of Stacks 09VA
is involved. -/
public theorem IsPseudoCoherentFromAfterPushforward.morphismRestrict {Z Y : Scheme.{u}}
    (i : Z ⟶ Y) [IsClosedImmersion i] (W : Y.Opens) (E : DerivedCategory Z.Modules) (m : ℤ)
    (h : IsPseudoCoherentFromAfterPushforward i E m) :
    IsPseudoCoherentFromAfterPushforward (i ∣_ W)
      ((restrictFunctor (i ⁻¹ᵁ W).ι).mapDerivedCategory.obj E) m := by
  have hi : Topology.IsClosedEmbedding i.toLRSHom.toShHom.hom.base :=
    DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom i
  have hiW : Topology.IsClosedEmbedding (i ∣_ W).toLRSHom.toShHom.hom.base :=
    DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom (i ∣_ W)
  have h₁ : RingedSpace.IsPseudoCoherentFrom (X := Y.toRingedSpace)
      ((RingedSpace.derivedPushforwardOXMod i.toLRSHom.toShHom hi).obj E) m :=
    (isPseudoCoherentFromAfterPushforward_iff i E m).mp h
  have h₂ := RingedSpace.isPseudoCoherentFrom_derivedRestrictModules _ m h₁ W
  have h₃ := h₂.of_iso (RingedSpace.derivedRestrictPushforwardObjIso i.toLRSHom.toShHom W hi E)
  have h₄ := RingedSpace.IsPseudoCoherentFrom.derivedPushforwardOXMod_congr _ _
    (RingedSpace.restrictHom_eq_morphismRestrict' i W) _ hiW _ _ h₃
  rw [isPseudoCoherentFromAfterPushforward_iff]
  exact h₄.of_iso
    ((RingedSpace.derivedPushforwardOXMod (i ∣_ W).toLRSHom.toShHom hiW).mapIso
      ((RingedSpace.derivedRestrictModulesIsoRestrictFunctor Z (i ⁻¹ᵁ W)).app E))

end AlgebraicGeometry.Scheme.Modules

end
