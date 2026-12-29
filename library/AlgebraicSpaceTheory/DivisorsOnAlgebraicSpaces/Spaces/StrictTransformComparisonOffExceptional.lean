/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformComparisonOffExceptional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFinality
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformSpaceEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedQuotientNoSupportedSections

/-!
# The comparison of Stacks 0864 is an isomorphism off the exceptional preimage

Let `S` be a scheme, let `A` be an algebraic space over `S`, let `Z ⊆ A` be a closed subspace,
let `b : A' ⟶ A` be the blowup of `A` in `Z`, let `f : X ⟶ A` be an algebraic space over `A` and
let `b'' : X'' ⟶ X` be the blowup of `X` in `f⁻¹Z`.  Stacks 0864, clause (1) asserts that the
canonical comparison `i : X'' ⟶ X ×_A A'` of
`StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformBlowupComparison.lean` is a closed immersion
whose image is the strict transform of `X`.

This file proves that `i` is an **isomorphism over the complement of the exceptional preimage**
`pr_{A'}^{-1}(b⁻¹Z) ⊆ X ×_A A'`, which is the part of that assertion visible to the universal
property of the blowup alone.  Over that complement the centre pulls back to a closed subspace
with no points, so the complement — and likewise its inverse image in `X''` — is an object of
the category `𝒞` of Stacks 085U for the centre `f⁻¹Z`, and the two unique morphisms to `X''` that
finality supplies are mutually inverse to the restriction of `i`.

## Main definitions

* `AlgebraicGeometry.Space.exceptionalPreimageClosedSubspace`: the exceptional preimage
  `pr_{A'}^{-1}(b⁻¹Z)` as a closed subspace of `X ×_A A'`.

## Main results

* `AlgebraicGeometry.Space.preimage_exceptionalPreimage_eq_preimage_centre`: the inverse image of
  the exceptional preimage along a morphism to `X ×_A A'` is the inverse image of `Z` along the
  composite to `A`.  This is the cartesian square of `X ×_A A'` read on subfunctors, and it is
  what makes the complement an object of `𝒞`.
* `AlgebraicGeometry.Space.definingIdealSheaf_strictTransform_of_isBlowupAlong`: **for a blowup
  the strict transform of `X` is honestly cut out by the ideal of sections supported on the
  exceptional preimage**, with no hypothesis beyond `b` being the blowup of `A` in `Z`.  The
  definition of `AlgebraicGeometry.Space.strictTransform` is an infimum of closed subspaces and
  in general need not be cut out by that ideal at all.

## Implementation notes

The argument is the one of `AlgebraicGeometry.Space.isIso_fromPreimage_openComplement`
(Stacks 085T, part (1)) transplanted from the blowup `b` to the comparison `i`, and it uses only
`AlgebraicGeometry.Space.IsBlowupAlong.existsUnique_lift`.

Everything rests on one subfunctor identity,
`AlgebraicGeometry.Space.preimage_exceptionalPreimage_eq_preimage_centre`: for a morphism
`g : Y ⟶ X ×_A A'` the inverse image of `pr_{A'}^{-1}(b⁻¹Z)` along `g` and the inverse image of
`Z` along `g ≫ pr_X ≫ f` are *the same* subfunctor, because `pr_X ≫ f = pr_{A'} ≫ b`.  So if `g`
factors through the complement of the exceptional preimage, then `f⁻¹Z` pulls back along
`g ≫ pr_X` to a closed subspace with no points
(`AlgebraicGeometry.Space.isEmpty_points_preimage_of_disjoint`), hence to an effective Cartier
divisor (`AlgebraicGeometry.Space.isEffectiveCartierDivisor_of_isEmpty_points`).

That applies to the inclusion of the complement itself and to the inclusion of its inverse image
in `X''`, so each receives a unique morphism to `X''` over `X`.  The section is the first of
them: its composite with `i` agrees with the inclusion of the complement on the projection to
`X` by construction, and on the projection to `A'` by the uniqueness of the classifying morphism
`AlgebraicGeometry.Space.strictTransformBlowUpClassifying` of `b`, so the two agree because
`X ×_A A'` is the fibre product.  The section lands in the inverse image of the complement, and
the two composites with the restriction of `i` are the identities, the second by the uniqueness
of the lift out of that inverse image.

## What is not proved

**Clause (1) of Stacks 0864 is not proved, here or anywhere in this library:** that `i` is a
closed immersion, and that its image is `AlgebraicGeometry.Space.strictTransformSubfunctor`.
Neither follows from the isomorphism proved here, which says nothing about `i` over the
exceptional preimage — precisely where a closed immersion is not an isomorphism.

Two inputs that older notes in this library record as missing are in fact available, and neither
closes the clause.

* Stacks 0863, part (2) **is** available with no hypothesis beyond the source's:
  `AlgebraicGeometry.Space.exists_strictTransform_eq_preimage_of_isBlowupAlong` of
  `DivisorsOnAlgebraicSpaces/Spaces/BlowupStrictTransformSpaceEtale.lean`.  The "what is not
  proved" section of
  `StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformBlowupComparison.lean` says otherwise and
  is out of date.
* That the strict transform is honestly cut out by the ideal of supported sections **is**
  available for a blowup:
  `AlgebraicGeometry.Space.definingIdealSheaf_strictTransform_of_isBlowupAlong` below, which
  rests on `AlgebraicGeometry.Space.strictTransform_exists_of_isEffectiveCartierDivisor`.

What the source's argument needs over and above those is the reduction itself: it checks the
clause étale-locally on `X` and quotes the scheme case, Stacks 080E part (1),
`AlgebraicGeometry.strictTransformBlowUpι`.  **The descent half of that reduction is available in
full**, and is recorded here so that it is not looked for again:

* being a closed immersion descends along a single surjective étale chart of the target,
  `AlgebraicGeometry.Space.isAlgebraicSpace_and_isClosedImmersion_of_surjectiveEtaleChart` of
  `library/AlgebraicSpaceTheory/AlgebraicSpaces/Descent/ClosedImmersionEtaleDescent.lean`, and the
  equivalence
  `AlgebraicGeometry.Space.isClosedImmersion_tfae` of Stacks 03M4, in
  `MorphismsOfAlgebraicSpaces/Descent/ClosedImmersionLocalCriterion.lean`; and it is fpqc
  local on the target by Stacks 0420,
  `AlgebraicGeometry.Space.isClosedImmersion_isLocalAtTarget_fpqc`;
* the image subfunctor base changes on the nose,
  `CategoryTheory.Subfunctor.range_eq_preimage_of_isPullback` of
  `library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Spaces/SubspacePreimage.lean`, with no
  hypothesis at all, and
  two subfunctors agreeing after pullback along a locally surjective morphism are equal,
  `CategoryTheory.Subfunctor.eq_of_isLocallySurjective` of
  `library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/SchematicLocus.lean`, fed by
  Stacks 05VM,
  `AlgebraicGeometry.Space.points_locallySurjective`.

Exactly one thing is missing: a comparison identifying the space-level strict transform of a
*representable* algebraic space with the scheme-level one.
`AlgebraicGeometry.Space.strictTransformSubfunctor` is built from
`AlgebraicGeometry.Space.supportedSectionsSubmodule` on the small étale site and nothing relates
it to `DCAG.StrictTransform.ideal`, which is built from `AlgebraicGeometry.supportedSections`
on the Zariski site; so the scheme case cannot be quoted at a chart.  That comparison is
Stacks 03DX, part (2), whose unavailability the implementation notes of
`library/SchemeTheory/Descent/AssociatedModule/SmallEtaleEssentialImage.lean` record;
the same obstruction is the one the "what is not proved" sections of
`library/AlgebraicSpaceTheory/DivisorsOnAlgebraicSpaces/Spaces/StrictTransformLocalGenerators.lean`
and
`library/AlgebraicSpaceTheory/DivisorsOnAlgebraicSpaces/Spaces/StrictTransformFittingRank.lean`
record for Stacks 0CZP
and 0CZQ.

A second route avoids the scheme case and runs inside the universal property.  It is blocked on
two statements of independent interest, neither of which this library has.

* That the inverse image of the centre on the strict transform is an effective Cartier divisor —
  the space-level counterpart of `AlgebraicGeometry.isCartierOver_strictTransform`, which the
  scheme level obtains from the strict transform being the scheme-theoretic image of the affine
  complement of the exceptional preimage.  Granted it, the universal property of `b''` yields an
  `l : X' ⟶ X''` over `X` with `l ≫ i` the inclusion of the strict transform, hence one of the
  two inclusions of the image assertion.
* That the structure sheaf of an algebraic space has no nonzero local section supported on an
  effective Cartier divisor.  Granted it, the ideal of supported sections pulls back to zero
  along `i` and the other inclusion follows.  The scheme-theoretic density that proves it *is*
  available — `isSchemeTheoreticallyDense_openComplement_of_isEffectiveCartierDivisor` of
  `library/AlgebraicSpaceTheory/DivisorsOnAlgebraicSpaces/Spaces/EffectiveCartierComplement.lean` —
  but the step from
  density to the vanishing of supported sections is not stated.

Clause (2) of Stacks 0864, that the strict transform of a module is the direct image along `i` of
the strict transform relative to `b''`, is not proved either.  It is the universal property
`AlgebraicGeometry.Space.exists_strictTransformSheafIso` applied at `Q = i_*F''`, and of its
three hypotheses exactly one is settled here: `hQ` is
`AlgebraicGeometry.Space.hasNoSectionsSupportedIn_modulePushforward_cokernel_supportedSections`,
unconditionally.  The other two are not.

* `Epi q` needs the direct image along `i` to be right exact and the unit of Stacks 03D7 to be an
  epimorphism, and both hold for a *closed immersion* — the space-level Stacks 08KS, in
  `AlgebraicGeometry.Space.preservesEpimorphisms_modulePushforward_of_isClosedImmersion` and
  `AlgebraicGeometry.Space.epi_modulePullbackAdjunction_unit_of_essImage_of_annihilated` fed
  `AlgebraicGeometry.Space.essImage_modulePushforward_of_annihilatedByKerIdeal`, each of which
  takes `IsClosedImmersion i.hom` as a hypothesis.  That `i` is a closed immersion is the first
  half of clause (1) and is not proved.
* `hq`, that `q` kills only sections supported on the exceptional preimage, is what the
  isomorphism proved here is the geometric half of: it additionally needs that the unit
  `G ⟶ i_*i^*G` of Stacks 03D7 is injective on the sections over a chart factoring through `i`,
  which is not stated for algebraic spaces — the small étale site has no restriction adjunction
  along an open subspace, so the scheme-level route through
  `AlgebraicGeometry.isIso_restrictFunctor_map_unit_of_section` is unavailable.

## References

* [Stacks Project, Tag 0864](https://stacks.math.columbia.edu/tag/0864)
* [Stacks Project, Tag 085T](https://stacks.math.columbia.edu/tag/085T)
* [Stacks Project, Tag 085U](https://stacks.math.columbia.edu/tag/085U)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 080E](https://stacks.math.columbia.edu/tag/080E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {A X A' X'' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A)
  (Z : ClosedSubspaces B S hS A.1) (b'' : X'' ⟶ X)

/-- The underlying subfunctor of an inverse image of a closed subspace is the inverse image of
its underlying subfunctor. -/
private theorem coe_preimageClosedSubspace {Y W : AlgebraicSpaces B S hS} (g : Y ⟶ W)
    (D : ClosedSubspaces B S hS W.1) :
    (preimageClosedSubspace g D).1 = D.1.preimage g.hom :=
  rfl

/-! ### The exceptional preimage and its open complement -/

/-- The exceptional preimage `pr_{A'}^{-1}(b⁻¹Z) ⊆ X ×_A A'` as a closed subspace, by
Stacks 083Q in the form `AlgebraicGeometry.Space.exceptionalPreimage_isClosedSubspace`. -/
abbrev exceptionalPreimageClosedSubspace :
    ClosedSubspaces B S hS (strictTransformPullback B S hS f b).1 :=
  ⟨exceptionalPreimage B S hS f b (preimageClosedSubspace b Z).1,
    exceptionalPreimage_isClosedSubspace B S hS f b (preimageClosedSubspace b Z).1
      (preimageClosedSubspace b Z).2⟩

/-! ### The inverse image of the centre along a morphism to the base change -/

/-- **The two inverse images of the centre agree.**  For a morphism `g : Y ⟶ X ×_A A'` the
inverse image along `g` of the exceptional preimage `pr_{A'}^{-1}(b⁻¹Z)` is the inverse image of
the centre `Z` along the composite `Y ⟶ X ×_A A' ⟶ X ⟶ A`.

This is the cartesian square `pr_X ≫ f = pr_{A'} ≫ b` read on subfunctors. -/
theorem preimage_exceptionalPreimage_eq_preimage_centre {Y : AlgebraicSpaces B S hS}
    (g : Y.1 ⟶ (strictTransformPullback B S hS f b).1) :
    (exceptionalPreimageClosedSubspace B S hS f b Z).1.preimage g =
      Z.1.preimage (g ≫ (strictTransformPullbackToSource B S hS f b).hom ≫ f.hom) := by
  have hsq : (strictTransformPullbackToSource B S hS f b).hom ≫ f.hom =
      (strictTransformPullbackToBlowUp B S hS f b).hom ≫ b.hom :=
    congrArg (·.hom) (AlgebraicSpaces.isPullback_fiberProduct B S hS f b).w
  rw [hsq]
  change ((Z.1.preimage b.hom).preimage
    (strictTransformPullbackToBlowUp B S hS f b).hom).preimage g = _
  rw [← Subfunctor.preimage_comp, ← Subfunctor.preimage_comp, Category.assoc]

/-- The inverse image of `f⁻¹Z` along `Y ⟶ X ×_A A' ⟶ X` is the inverse image of `Z` along the
composite to `A`. -/
theorem preimage_preimageClosedSubspace_comp_toSource {Y : AlgebraicSpaces B S hS}
    (g : Y.1 ⟶ (strictTransformPullback B S hS f b).1) :
    (preimageClosedSubspace f Z).1.preimage
        (g ≫ (strictTransformPullbackToSource B S hS f b).hom) =
      Z.1.preimage (g ≫ (strictTransformPullbackToSource B S hS f b).hom ≫ f.hom) := by
  rw [coe_preimageClosedSubspace, ← Subfunctor.preimage_comp, Category.assoc]

/-! ### The strict transform of a blowup is honestly cut out by the supported-sections ideal -/

/-- **For a blowup the strict transform of `X` is honestly cut out by the ideal of sections
supported on the exceptional preimage.**  The defining ideal sheaf of
`AlgebraicGeometry.Space.strictTransform` is
`AlgebraicGeometry.Space.strictTransformIdealSubmodule`, with no hypothesis beyond `b` being the
blowup of `A` in `Z`.

`AlgebraicGeometry.Space.strictTransform` is defined as the infimum of the closed subspaces whose
defining ideal is dominated, chart by chart, by the ideal of supported sections, which in general
need not be cut out by that ideal at all.  For a blowup it is:  the exceptional divisor `b⁻¹Z` is
an effective Cartier divisor on `A'` — one half of the universal property of Stacks 085U,
`AlgebraicGeometry.Space.IsBlowupAlong.isPullbackDefined` — so
`AlgebraicGeometry.Space.strictTransform_exists_of_isEffectiveCartierDivisor` produces a closed
subspace with that defining ideal, and
`AlgebraicGeometry.Space.strictTransformSubfunctor_eq_of_definingIdealSheaf_eq` identifies the
infimum with it. -/
theorem definingIdealSheaf_strictTransform_of_isBlowupAlong (hb : IsBlowupAlong B S hS Z b) :
    definingIdealSheaf B S hS (strictTransformPullback B S hS f b)
        (strictTransform B S hS f b (preimageClosedSubspace b Z).1) =
      strictTransformIdealSubmodule B S hS f b (preimageClosedSubspace b Z).1 := by
  obtain ⟨Z₀, hZ₀⟩ := strictTransform_exists_of_isEffectiveCartierDivisor B S hS f b
    (preimageClosedSubspace b Z) hb.isPullbackDefined
  have h : strictTransform B S hS f b (preimageClosedSubspace b Z).1 = Z₀ :=
    Subtype.ext (strictTransformSubfunctor_eq_of_definingIdealSheaf_eq B S hS f b
      (preimageClosedSubspace b Z).1 Z₀ hZ₀)
  rw [h]
  exact hZ₀

/-! ### The comparison for the blowups constructed in Stacks 085Q

Nothing below assumes that anything
*is* a blowup: `b` is the morphism `AlgebraicGeometry.Space.blowUpAlongHom'` constructed in
Stacks 085Q for the centre `Z ⊆ A`, `b''` is the same construction for the centre `f⁻¹Z ⊆ X`, and
that each is the blowup of its centre is the theorem
`AlgebraicGeometry.Space.isBlowupAlong_blowUpAlongHom'`.  What is carried instead is the
construction data of Stacks 085Q, once for each of the two spaces being blown up, exactly as in
`StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformBlowupComparison.lean`.
-/

end AlgebraicGeometry.Space

end
