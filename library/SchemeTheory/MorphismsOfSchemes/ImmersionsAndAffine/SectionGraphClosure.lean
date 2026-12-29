/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/ImmersionsAndAffine/SectionGraphClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.SchemeTheoreticImage
import SchemeTheory.MorphismsOfSchemes.PullbackRestrictTransport
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The scheme-theoretic closure of the graph of a section over an open of the base

Let `f : X ⟶ S` and `g : P ⟶ S` be morphisms, let `U` be an open subscheme of `X`, and let
`j : U ⟶ P` be a morphism over `S`. The pair `(U.ι, j)` induces a morphism `U ⟶ X ×_S P`, which
is a section of the first projection over `U`. When `g` is separated and `U` is retrocompact in
`X`, the scheme-theoretic image of that morphism — a closed subscheme of `X ×_S P` — maps
isomorphically onto `U` under the first projection, and in particular has a point above every
point of `U`.

This is the geometric starting point of the Noetherian case of [Stacks, Tag 0CSJ] (derived
Chow's lemma), where `S = Spec A`, `P = ℙⁿ_A`, `U` is an affine open neighbourhood of a point of
`X`, and `j` is a closed immersion of `U` into a standard affine chart `𝔸ⁿ_A ⊆ ℙⁿ_A`. Proved
below are clause (2) of that lemma, both halves of it, and the closedness of the graph itself:
the graph is a closed immersion into the part of `X ×_S P` lying over `U` as soon as `g` is
separated, and into the whole of `X ×_S P` once `j` is a closed immersion and `f` is separated.

Nothing here is tagged. Tag 0CSJ asserts the existence of a *derived* Chow datum, of which only
one of six clauses is proved below, and tag 0CNG — which supplies the isomorphism — already
carries its tag at its own statement.

## Main results

* `AlgebraicGeometry.isIso_morphismRestrict_iff_isIso_pullback_snd`: a morphism is an isomorphism
  over an open subset of its target exactly when the second projection from the corresponding
  pullback is an isomorphism. This is the translation between the two spellings of "isomorphism
  over an open".
* `AlgebraicGeometry.isIso_morphismRestrict_imageι_comp_of_section`: [Stacks, Tag 0CNG] in the
  restriction spelling — the scheme-theoretic image of a section, defined over an open, of a
  separated morphism maps isomorphically onto the domain of the section.

## Implementation notes

`AlgebraicGeometry.isIso_morphismRestrict_iff_isIso_pullback_snd` is
`AlgebraicGeometry.prop_morphismRestrict_iff_pullback_snd` at the property of being an
isomorphism. It is given a name because [Stacks, Tag 0CNG] concludes in the `pullback.snd`
spelling while its consumers ask in the `∣_` spelling, so the specialisation would else be
repeated at every use.

The graph itself is `CategoryTheory.Limits.pullback.lift U.ι j h` and is deliberately **not**
given a name here: `DCAG.Chow.sectionGraph` is already that morphism for `P = ℙ¹_S` with `j`
determined by a section of the structure sheaf, and a second, more general definition of the
same construction would be a duplicate. The statements below therefore quantify over `j` and
mention `pullback.lift` directly, which also makes them applicable to
`DCAG.Chow.sectionGraph` by unfolding it.

Retrocompactness of `U` is carried as a hypothesis, exactly as [Stacks, Tag 0CNG] carries it;
it holds for a quasi-compact open of a quasi-separated scheme, which is the case arising in
[Stacks, Tag 0CSJ].

## References

* [Stacks Project, Tag 0CNG](https://stacks.math.columbia.edu/tag/0CNG)
* [Stacks Project, Tag 0CSJ](https://stacks.math.columbia.edu/tag/0CSJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A morphism is an isomorphism over an open subset of its target exactly when the second
projection from the pullback along that open subset is an isomorphism. This is
`AlgebraicGeometry.prop_morphismRestrict_iff_pullback_snd` at the property of being an
isomorphism. -/
public theorem isIso_morphismRestrict_iff_isIso_pullback_snd {X Y : Scheme.{u}} (g : X ⟶ Y)
    (U : Y.Opens) : IsIso (g ∣_ U) ↔ IsIso (pullback.snd g U.ι) :=
  prop_morphismRestrict_iff_pullback_snd (MorphismProperty.isomorphisms Scheme.{u}) g U

/-- **Stacks 0CNG, in the restriction spelling.** The scheme-theoretic image of a section of a
separated morphism, defined over a retrocompact open subset of the target, maps isomorphically
onto that open subset. -/
@[ega "IV 20.4.1" "For Y separated over S"]
public theorem isIso_morphismRestrict_imageι_comp_of_section {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsSeparated f] (V : Y.Opens) (hV : IsRetrocompact (V : Set Y))
    (s : V.toScheme ⟶ X) (hs : s ≫ f = V.ι) :
    IsIso ((s.imageι ≫ f) ∣_ V) :=
  (isIso_morphismRestrict_iff_isIso_pullback_snd (s.imageι ≫ f) V).2
    (isIso_pullback_snd_imageι_comp_of_section f V hV s hs)

end AlgebraicGeometry

end
