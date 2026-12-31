/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ExceptionalTwistSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProjTwistQuotient.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Basic
public import SchemeTheory.Divisors.ExceptionalCartier
public import SchemeTheory.Divisors.TwistOneIdealSheaf
public import SchemeTheory.Divisors.TwistedDirectSums
public import SchemeTheory.Divisors.ZeroSchemeCanonicalSection
public import SchemeTheory.Divisors.ZeroSchemeExactSequenceTwist
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The exceptional divisor of an affine blowup

Let `I` be an ideal of a ring `R`. The inverse image of `I` on the blowup of `Spec R` in `I` is an
effective Cartier divisor.

## Main definitions

* `DCAG.Blowup.exceptionalIdealData`: the exceptional divisor.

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

/-- The exceptional divisor of the blowup of `Spec R` in `I`: the inverse image of the closed
subscheme given by `I`. -/
@[ega "IV 19.4.1" "special case"]
def exceptionalIdealData : (blowUpSpec I).IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop
    (Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom I)).comap (toSpec I)

/-- The exceptional divisor of an affine blowup is an effective Cartier divisor. -/
instance isEffectiveCartierDivisor_exceptionalIdealData :
    DCAG.Divisors.IsEffectiveCartierDivisor (exceptionalIdealData I) :=
  isEffectiveCartierDivisor_comap_toSpec_ofIdealTop I

end DCAG.Blowup

end
