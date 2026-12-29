/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ExceptionalTwistSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProjTwistPowers.Basic
public import SchemeTheory.Divisors.TwistOneIdealSheaf
public import SchemeTheory.Divisors.TwistedDirectSums
public import SchemeTheory.Divisors.ZeroSchemeCanonicalSection
public import SchemeTheory.Divisors.ZeroSchemeExactSequenceTwist
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The twist short exact sequence of a blowup

Let `R` be a commutative ring, `I ⊆ R` an ideal and `X = Proj (⨁ₙ Iⁿ)` the blowup of `Spec R` in
`I`, with exceptional divisor `E` and inclusion `i : E ⟶ X`. This file proves that

`0 ⟶ 𝒪_X(n + 1) ⟶ 𝒪_X(n) ⟶ i_* i^* 𝒪_X(n) ⟶ 0`

is short exact for every `n : ℤ`. This is the sequence the proofs of parts (4) and (5) of
[Stacks, Tag 0AGS] run their descending induction along; there it is written
`0 → 𝒪_X(n) → 𝒪_X(n-1) → i_*𝒪_E(n-1) → 0`, which is the shape
`DCAG.Blowup.shortExact_twist_exceptional` below at `(m, n) = (n, n - 1)`.

## The two inputs

The sequence is the twisted sequence of [Stacks, Tag 0C6K] at the exceptional divisor,
`DCAG.Divisors.isShortExactTwistSequence_canonicalSections`, whose middle term is
`𝒪_X(n+1) ⊗ 𝒪_X(E)`. What identifies that with `𝒪_X(n)` is the composite of the two facts the
source quotes as `𝒪_X(-E) = 𝒪_X(1)`:

* `DCAG.Blowup.twistOneIsoExceptionalIdealSheafOfIdealTop`, part (3) of [Stacks, Tag 02OS] for
  the affine blowup: the twist `𝒪_X(1)` is the ideal sheaf `ℐ_E`;
* `DCAG.AlgebraicGeometry.ProjTwistPowers.twistMulIso`, the multiplication
  `𝒪_X(n) ⊗ 𝒪_X(1) ≅ 𝒪_X(n + 1)`, available because the Rees algebra is generated in degree one
  (`DCAG.Blowup.adjoin_reesGradingZero_reesGrading_one_eq_top`).

Neither is used in the direction of a duality computation: `𝒪_X(n+1) ⊗ 𝒪_X(E) ≅ 𝒪_X(n)` is
obtained by tensoring both sides with `𝒪_X(1)`, where the evaluation pairing
`𝒪_X(E) ⊗ ℐ_E ≅ 𝒪_X` (`DCAG.Divisors.invertibleSheafPairing`) collapses the left-hand side to
`𝒪_X(n+1)` and the multiplication collapses the right-hand side to the same, and then taking the
preimage of the resulting isomorphism under the equivalence `- ⊗ 𝒪_X(1)`.

## Main definitions

* `DCAG.Blowup.exceptionalIdealData`: the exceptional divisor of the affine blowup, the inverse
  image of the centre, as a quasi-coherent sheaf of ideals on `X`.

## Implementation notes

**No `stacks` attribute is attached.** The sequence is an internal step of the proof of
[Stacks, Tag 0AGS] and of the proof of [Stacks, Tag 0AGQ]; it is not an assertion of either tag,
nor of [Stacks, Tag 02OS]. The twisted sequence of [Stacks, Tag 0C6K] it specializes carries that
tag already, in
`library/SchemeTheory/Divisors/ZeroSchemeExactSequenceTwist.lean`.

**The second map is the unit at `𝒪_X(n)`, not a conjugate of the unit at
`𝒪_X(n+1) ⊗ 𝒪_X(E)`.** Transporting the twisted sequence along an isomorphism `e` of its middle
term replaces the unit `η` at the old middle term by `e⁻¹ ≫ η ≫ i_*i^*e`, and naturality of the
unit of the adjunction rewrites that as the unit at the new middle term, so no conjugation
survives in the statement. The transport itself is `CategoryTheory.ShortComplex.isoMk` followed
by `CategoryTheory.ShortComplex.shortExact_of_iso`.

**The monoidal structure is needed at two spellings of the sheaf of rings**, because the twists
state their own type over the `sheafCompose` spelling `DCAG.AlgebraicGeometry.projRingSheaf`
while the divisor sheaf and the tensor product are written over
`AlgebraicGeometry.Scheme.ringCatSheaf`; the two are equal by `rfl` but instance search is
syntactic.

## References

* [Stacks Project, Tag 0AGS](https://stacks.math.columbia.edu/tag/0AGS)
* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal
  AlgebraicGeometry.schemeModulesSymmetric

universe u

namespace DCAG.Blowup

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- **The exceptional divisor of the affine blowup**, as a quasi-coherent sheaf of ideals on
`Proj (⨁ₙ Iⁿ)`: the inverse image of the centre, the centre being the ideal sheaf on `Spec R`
that `I` determines through `AlgebraicGeometry.Scheme.ΓSpecIso`. -/
@[ega "IV 19.4.1" "special case"]
def exceptionalIdealData : (blowUpSpec I).IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop
    (Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom I)).comap (toSpec I)

/-- The exceptional divisor `DCAG.Blowup.exceptionalIdealData I` of the affine blowup is an
effective Cartier divisor. -/
instance isEffectiveCartierDivisor_exceptionalIdealData :
    DCAG.Divisors.IsEffectiveCartierDivisor (exceptionalIdealData I) :=
  isEffectiveCartierDivisor_comap_toSpec_ofIdealTop I

end DCAG.Blowup

end
