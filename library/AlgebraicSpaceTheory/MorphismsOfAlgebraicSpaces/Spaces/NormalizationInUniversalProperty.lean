/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NormalizationInUniversalProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Separated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralClosureSheaf
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedFactorThroughClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Thickenings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecDirectImage

/-!
# The universal property of the relative normalization

Let `f : Y ⟶ X` be a morphism of algebraic spaces over `S` and let `ν : X' ⟶ X` be the
normalization of `X` in `Y`, with its factorization `f = ν ∘ f'`.  Stacks 0823 says that this
factorization is characterized by two properties: `ν` is integral, and every factorization
`f = π ∘ g` through an integral morphism `π : Z ⟶ X` of algebraic spaces receives a *unique*
morphism `h : X' ⟶ Z` with `f' ∘ h = g` and `π ∘ h = ν`; and moreover that this `h` is the
normalization of `Z` in `Y`.

The conjunction of the two properties is `AlgebraicGeometry.Space.IsRelativeNormalization` of
`StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.RelativeNormalization`.  This file proves all
three assertions of the tag: that the two properties determine the factorization up to a
unique isomorphism, that the comparison morphism `h` is again a relative normalization, and
that the factorization constructed in
`StacksFrontier.AlgebraicGeometry.Spaces.NormalizationIn` has the two properties.

## Main definitions

* `AlgebraicGeometry.Space.pushforwardAlgebraHom` is the morphism of direct-image algebras
  attached to a morphism of algebraic spaces affine over `X` by the anti-equivalence of
  Stacks 081V.
* `AlgebraicGeometry.Space.IntegralAlgebraDictionary` is the clause of Stacks 03ZP which reads
  integrality of a morphism affine over `X` off its algebra, in both directions.

## Main results

* `AlgebraicGeometry.Space.isAffineHom_of_isIntegralHom`: an integral morphism of algebraic
  spaces is affine.

## Implementation notes

**The shape of the two properties.**  A morphism `h : X' ⟶ Z` of the over-category `Over X`
carries the equation `π ∘ h = ν` in its structure, so that equation is not a side condition
but the typing of `h`; the source's commutative diagram is exactly a morphism of `Over X`, and
its uniqueness is `ExistsUnique`.  The test objects `Z` are algebraic spaces over `S`, as in
the source.  No quasi-compactness or quasi-separatedness hypothesis appears: those enter the
source only through the existence of the normalization, which is the content of Stacks 0822
and not of this tag, and the two formal results below hold for every factorization with the
two properties.

**What is carried for the canonical factorization, and why none of it is the content of this
tag.**  `AlgebraicGeometry.Space.isRelativeNormalization_toNormalizationIn` is stated for the
`ν` and `f'` of `StacksFrontier.AlgebraicGeometry.Spaces.NormalizationIn`, so it carries the four
hypotheses that definition carries — the anti-equivalence `E` and base-change compatibility
`C` of Stacks 081V, quasi-coherence `hqc` of `f_* 𝒪_Y` from Stacks 03M9 and `hqc'` of the
integral closure from Stacks 0820, and the identity clause `hid` of Stacks 03G8 — together
with three more:

* `hloc`, the hypothesis `IsIntegralLocalOnAffineCharts` of
  `AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralClosureSheaf`: over an affine
  chart a locally
  integral section is integral.  It is the other assertion of Stacks 0820, and it is what
  makes the integral closure an *integral* algebra sheaf, which is property (1).
* `D : IntegralAlgebraDictionary`, the translation of Stacks 03ZP between integral morphisms
  affine over `X` and integral algebras.  Both directions are used: the forward one gives
  property (1), the backward one supplies the integrality of the algebra `ℬ = π_* 𝒪_Z` of a
  test object, which is the hypothesis of the universal property of the integral closure.
  Neither direction is available, for the same reason the anti-equivalence is not: passing
  between the sections of a quasi-coherent sheaf over an affine chart and the represented base
  change is Descent, Proposition 03DX(2); see the implementation notes of
  `AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralClosureSheaf`.
* `P : RelativeSpecUniversalProperty`, the universal property of the relative spectrum,
  `Mor_X(T, \underline{Spec}_X(𝒜)) = Hom_{𝒪_X}(𝒜, (T ⟶ X)_* 𝒪_T)`.  This is the input the
  source itself cites for the existence and uniqueness of `h`, as the functoriality of the
  relative spectrum; `AlgebraicGeometry.Space.relativeSpec` is built from the anti-equivalence
  of Stacks 081V, which gives this bijection only for a source `T` affine over `X`, and an
  arbitrary `T` needs in addition the formula for the sections of a direct image of sheaves of
  commutative rings that the implementation notes of
  `AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAlgebraAntiEquivalence` record as
  absent.  Its
  two compatibility fields pin it to the rest of the development rather than leaving it free:
  `equiv_affine` says that on an affine source it is the anti-equivalence, and
  `equiv_relativeSpecDirectImageMap` says that the canonical morphism of Stacks 081X
  corresponds to the canonical identification of `(\underline{Spec}_X(f_*𝒪_Y) ⟶ X)_* 𝒪` with
  `f_* 𝒪_Y`.  Those two are what let
  `AlgebraicGeometry.Space.RelativeSpecUniversalProperty.equiv_toNormalizationIn` be *proved*:
  the morphism `f'` corresponds to the inclusion `𝒪' ⊂ f_* 𝒪_Y`, which is the step the
  universal property of the normalization turns on, and it is a computation with the
  anti-equivalence rather than an assumption.

**The proof of the second property.**  It is the source's: the algebra `ℬ` of the test object
is integral, so its map `χ : ℬ ⟶ f_* 𝒪_Y` factors through the integral closure `𝒪'` and does so
in exactly one way — that is
`AlgebraicGeometry.Space.AlgebraSheaf.existsUnique_hom_integralClosureSheaf` of
`StacksFrontier.AlgebraicGeometry.Spaces.IntegralClosureUniversal`, the step the source performs
with Stacks 0820 — and the universal property of the relative spectrum turns that unique
factorization of algebras into the unique factorization of morphisms.  Nothing is chosen: the
morphism `h` is the image of the corestriction of `χ` under a bijection, and the source's "the
commutativity of the diagram is left to the reader" is the computation
`equiv_toNormalizationIn` together with the two-sided faithfulness of that bijection.

## References

* [Stacks Project, Tag 0823](https://stacks.math.columbia.edu/tag/0823)
* [Stacks Project, Tag 0822](https://stacks.math.columbia.edu/tag/0822)
* [Stacks Project, Tag 0821](https://stacks.math.columbia.edu/tag/0821)
* [Stacks Project, Tag 0820](https://stacks.math.columbia.edu/tag/0820)
* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 081X](https://stacks.math.columbia.edu/tag/081X)
* [Stacks Project, Tag 081Z](https://stacks.math.columbia.edu/tag/081Z)
* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

/-! ### Integral morphisms are affine -/

/-- An integral morphism of algebraic spaces over `S` is affine: an integral morphism of
schemes is affine, so the representative of a base change to an affine test object is affine
over that test object. -/
theorem isAffineHom_of_isIntegralHom {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hf : IsIntegralHom B S hS f) : IsAffineHom B S hS f := by
  refine (isAffineHom_iff_holdsOnAffineBaseChange f).2 fun Z hZ g => ?_
  obtain ⟨W, p, q, hpb, hW, hp⟩ := hf Z hZ g
  exact ⟨W, p, q, hpb, hW, hp.toIsAffineHom⟩

end AlgebraicGeometry.Space

end
