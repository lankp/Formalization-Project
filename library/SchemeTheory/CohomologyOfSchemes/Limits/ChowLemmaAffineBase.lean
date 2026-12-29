/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/ChowLemmaAffineBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.ProjectiveSpaceImmersion
public import SchemeTheory.CohomologyOfSchemes.Limits.ChowLemmaNoetherian
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.StandardAffineChart
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Chow's lemma over an affine Noetherian base

Chow's lemma over a Noetherian base was proved in
`library/SchemeTheory/CohomologyOfSchemes/Limits/ChowLemmaNoetherian.lean` from one named condition
on the
base, `AlgebraicGeometry.AffineImmersionIntoProjectiveSpace`: that every affine scheme locally of
finite type over the base admits an immersion into a projective space over the base, over the
base. This file discharges that condition over an **affine** base, so that Chow's lemma over an
affine Noetherian base is unconditional.

The discharge is immediate from
`AlgebraicGeometry.exists_isImmersion_projectiveSpaceOver_of_isAffine`: the coordinate ring of an
affine scheme of finite type over an affine base is a quotient of a polynomial ring over the
coordinate ring of the base, so the scheme closed-immerses into an affine space over the base,
and an affine space over the base is a standard chart of a projective space over the base.

## Main results

* `AlgebraicGeometry.affineImmersionIntoProjectiveSpace_of_isAffine`: the condition holds over
  any affine base — no Noetherian hypothesis is needed for it.
* `AlgebraicGeometry.hasChowModificationIsoOnDenseOpen_of_isAffine`: **Chow's lemma over an
  affine Noetherian base**, unconditionally, with the dense open over which the modification is
  an isomorphism.

## Implementation notes

No `@[stacks 0200]` attribute is attached. Tag 0200 is Chow's lemma over an arbitrary Noetherian
base, and what is proved here is its affine-base case. The general case is not obtained by
proving `AffineImmersionIntoProjectiveSpace` for a general Noetherian base: that condition asks
for an immersion into a projective space over the *whole* base, which for an affine scheme of
finite type over a base that is not affine is the assertion that it is quasi-projective over the
base, and the construction of Chow's lemma does not supply it. The general case instead has to
localise the choice of charts over an affine open covering of the base.

The affine-base case is nevertheless the case the theory of coherent higher direct images
consumes, since
`AlgebraicGeometry.ProperCoherentImage.higherDirectImageIsCoherent_iff_overAffineBase` reduces
coherence of the higher direct images of a proper morphism to an affine base.

## References

* [Stacks Project, Tag 0200](https://stacks.math.columbia.edu/tag/0200)
* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

/-- **Every affine scheme locally of finite type over an affine base immerses into a projective
space over that base.** This discharges the one input of Chow's lemma over a Noetherian base,
`AlgebraicGeometry.AffineImmersionIntoProjectiveSpace`, whenever the base is affine; the
Noetherian hypothesis plays no part. -/
theorem affineImmersionIntoProjectiveSpace_of_isAffine (S : Scheme.{u}) [IsAffine S] :
    AffineImmersionIntoProjectiveSpace S := by
  intro Y g hY hg
  have := hY
  have := hg
  exact exists_isImmersion_projectiveSpaceOver_of_isAffine g

/-- **Chow's lemma over an affine Noetherian base.** A separated morphism of finite type
`f : X ⟶ S` with `S` affine and Noetherian admits a proper surjective `π : Y ⟶ X` and an
immersion `Y ⟶ ℙⁿ_S` over `S`, with `π` an isomorphism above a dense open subscheme of `X`.

This is `AlgebraicGeometry.hasChowModificationIsoOnDenseOpen_of_affineImmersion` with its
hypothesis discharged by `affineImmersionIntoProjectiveSpace_of_isAffine`. -/
@[ega "II 5.6.1" "(i), special case, (ii)"]
theorem hasChowModificationIsoOnDenseOpen_of_isAffine {X S : Scheme.{u}} (f : X ⟶ S)
    [IsAffine S] [IsNoetherian S] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    HasChowModificationIsoOnDenseOpen f :=
  hasChowModificationIsoOnDenseOpen_of_affineImmersion f
    (affineImmersionIntoProjectiveSpace_of_isAffine S)

end AlgebraicGeometry

end
