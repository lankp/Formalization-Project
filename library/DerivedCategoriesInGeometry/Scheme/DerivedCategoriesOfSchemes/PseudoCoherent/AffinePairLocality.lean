/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffinePairLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffinePairComparison
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.AffinePairs
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.StandardOpenSideCondition
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Relative pseudo-coherence is tested on every compatible pair of affine opens

Let `f : X ⟶ S` be a morphism of schemes locally of finite type and let `E` be an object of the
derived category of `𝒪_X`-modules. Relative `m`-pseudo-coherence of `E` asks for *some* affine
open cover of `S` and, over each of its members, *some* affine open cover of its inverse image on
which the equivalent conditions of Stacks 09VC hold. This file proves that the conditions then
hold on *every* compatible pair of affine opens, which is Stacks 09UJ, and deduces that relative
`m`-pseudo-coherence is inherited by the restriction of `f` to compatible open subschemes.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_iff_forall_affinePair`: **Stacks 09UJ**, the
  equivalence of relative `m`-pseudo-coherence with the condition at every compatible pair of
  affine opens.

## Implementation notes

The implication from the condition at every affine pair is
`AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_of_forall_affinePair`; all the work is in the
other one, and it is organised around the predicate of Stacks 09VD and 09VE on a morphism of
affine schemes: the existence of *some* closed immersion into a finite-dimensional affine space
over the target along which the derived pushforward of the object is `m`-pseudo-coherent. Four
moves on that predicate are needed:

* `AlgebraicGeometry.exists_isPseudoCoherentFromAfterPushforward_restrict_affineOpen`: shrink the
  source to an affine open. This is Stacks 09VD
  (`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_restrict`) at the
  standard open `⊤ = D(1)` of the base.
* `AlgebraicGeometry.exists_isPseudoCoherentFromAfterPushforward_openSource`: the same along an
  open immersion of the source which need not be the inclusion of an open subscheme, which is
  what lets the moves be chained at a scheme of the form `B ⊆ U` for `B` an affine open of an
  affine open `U` of `X`.
* `AlgebraicGeometry.exists_isPseudoCoherentFromAfterPushforward_shrinkBase`: shrink the base
  along an open immersion through which the structure morphism factors.
* `AlgebraicGeometry.exists_isPseudoCoherentFromAfterPushforward_basicOpenBase`: enlarge the base
  from a standard open back to the whole affine scheme — Stacks 09VD again, this time at the
  affine open `⊤` of the source.

Shrinking the base is where the base change `𝔸ⁿ_W = 𝔸ⁿ_S ×_S W` enters, and it is kept free of
any derived-functor base-change theorem: the closed immersion `i : X ⟶ 𝔸ⁿ_S` factors through the
*open* subscheme `𝔸ⁿ_W ⊆ 𝔸ⁿ_S`, so
`AlgebraicGeometry.Scheme.Modules.IsPseudoCoherentFromAfterPushforward.morphismRestrict` already
restricts the condition to it. That factorisation, together with the transport of the condition,
is `AlgebraicGeometry.Scheme.Modules.exists_isPseudoCoherentFromAfterPushforward_factor`, stated
for an arbitrary open immersion of the target.

The argument itself is the source's. Given an arbitrary affine pair `U ⊆ f ⁻¹ᵁ V`, every point of
`U` lies in a member `P` of the given cover of the inverse image of a member `T` of the given
cover of `S`, and its image in `V` lies in a standard open `D(r) ⊆ V` contained in `ι_V⁻¹T`. On
an affine open `B` of `U` inside `ι_U⁻¹P ∩ (f|_U)⁻¹D(r)` the four moves carry the condition from
`(P ⟶ T, E|_P)` to `(B ⟶ V, E|_B)`: shrink the source from `P` to `B`, shrink the base from `T`
to `D(r)`, enlarge it from `D(r)` to `V`. Finitely many standard opens of `U` of this kind cover
`U`, because `U` is affine hence quasi-compact, and Stacks 09VE
(`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_some_iff_forall_standardCover`) glues
them.

The derived categories are the ones provided by `CategoryTheory.HasDerivedCategory.standard`,
which is made a local instance; there is no global instance, so a user of these results makes the
same declaration.

## References

* [The Stacks Project, Lemma 36.61.5 (09UJ)](https://stacks.math.columbia.edu/tag/09UJ)
* [The Stacks Project, Definition 36.61.1 (09UI)](https://stacks.math.columbia.edu/tag/09UI)
* [The Stacks Project, Lemma 36.61.2 (09VC)](https://stacks.math.columbia.edu/tag/09VC)
* [The Stacks Project, Lemma 36.61.3 (09VD)](https://stacks.math.columbia.edu/tag/09VD)
* [The Stacks Project, Lemma 36.61.4 (09VE)](https://stacks.math.columbia.edu/tag/09VE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Affine space over an open subscheme is an open subscheme of affine space -/

/-- Affine space over an open subscheme of `T` is an open subscheme of affine space over `T`,
because `𝔸ⁿ_S ⟶ 𝔸ⁿ_T` is the base change of `S ⟶ T` along `𝔸ⁿ_T ⟶ T`
(`AlgebraicGeometry.AffineSpace.isPullback_map`). -/
public instance isOpenImmersion_affineSpace_map {n : Type u} {S T : Scheme.{u}} (b : S ⟶ T)
    [IsOpenImmersion b] : IsOpenImmersion (AffineSpace.map n b) :=
  MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := n) b).flip ‹IsOpenImmersion b›

/-- Affine space over an isomorphic base is isomorphic, by the same base change. -/
public instance isIso_affineSpace_map {n : Type u} {S T : Scheme.{u}} (b : S ⟶ T) [IsIso b] :
    IsIso (AffineSpace.map n b) :=
  MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := n) b).flip ‹IsIso b›

attribute [local instance] HasDerivedCategory.standard

/-! ### Stacks 09UJ -/

namespace Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- **Stacks 09UJ.** For `f : X ⟶ S` locally of finite type, `E` an object of the derived
category of `𝒪_X`-modules and `m` an integer, `E` is relatively `m`-pseudo-coherent if and only
if the local condition of Stacks 09UI holds at every compatible pair of affine opens
`U ⊆ f ⁻¹ᵁ V`.

The two implications are
`AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_of_forall_affinePair` and
`AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFromOnAffinePair_of_isPseudoCoherentFrom`. -/
@[stacks 09UJ "affine-open characterization"]
public theorem isPseudoCoherentFrom_iff_forall_affinePair [LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules) (m : ℤ) : AffinePairComparison f E m :=
  ⟨fun hE => isPseudoCoherentFromOnAffinePair_of_isPseudoCoherentFrom f hE,
    isPseudoCoherentFrom_of_forall_affinePair f E m⟩

end Scheme.Hom

end AlgebraicGeometry

end
