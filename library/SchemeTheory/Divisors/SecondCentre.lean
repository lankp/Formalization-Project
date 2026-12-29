/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/SecondCentre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AffineExtend.Induction
public import SchemeTheory.Divisors.AdmissibleComposition
public import SchemeTheory.Divisors.IsoOffCentre
public import SchemeTheory.Divisors.SecondCentreFactorization
public import SchemeTheory.Divisors.SecondCentreChart
public import SchemeTheory.Divisors.RelativeProjSituation.QuasiCompact
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Capture
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Operations
public import SchemeTheory.MoreOnFlatness.BlowingUp.FiniteTypeIdealSheaf

/-!
# The second-centre factorization

Let `Y` be a quasi-compact and quasi-separated scheme, let `I` be a finitely presented centre on
`Y` with blowup `b : Y' = Bl_I(Y) ⟶ Y` and exceptional ideal `E = I·𝒪_{Y'}`, and let `Z'` be a
finitely presented centre on `Y'`. Then there are `d > 0` and a finite-type ideal sheaf
`J ≤ Iᵈ` on `Y` with

* `J·𝒪_{Y'} = Eᵈ · Z'`, and
* `J` agreeing with `Iᵈ` outside `Supp I ∪ b(Supp Z')`.

This is `DCAG.Blowup.SecondCentreFactorization`, the input that turns two successive blowups
into one: it is what the amalgamation of two successive centres in
`library/SchemeTheory/Divisors/SuccessiveCentre.lean` and of two flattening centres in
`library/SchemeTheory/MoreOnFlatness/Flattening/IteratedCentreFlatness.lean` carry as a
hypothesis. It is discharged here by delegation to `DCAG.Blowup.exists_factorization_blowUp`
of `library/SchemeTheory/Divisors/SecondCentreFactorization.lean`, which proves exactly
this existential in the vocabulary of the blowup charts and is also what makes
`DCAG.Blowup.IsAdmissibleBlowup.comp` unconditional. One proof body therefore serves both the
predicate and the composition theorem.

## Main results

* `AlgebraicGeometry.secondCentreFactorization`: the statement above.

## References

* [Stacks Project, Tag 0803](https://stacks.math.columbia.edu/tag/0803)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- **The second-centre factorization.** For a finitely presented centre `I` on a quasi-compact
quasi-separated scheme `Y` and a finitely presented centre `Z'` on the blowup
`b : Bl_I(Y) ⟶ Y`, there are `d > 0` and a finite-type ideal sheaf `J ≤ Iᵈ` on `Y` whose inverse
image is `Eᵈ · Z'`, for `E` the exceptional ideal, and which agrees with `Iᵈ` away from
`Supp I ∪ b(Supp Z')`.

This discharges `DCAG.Blowup.SecondCentreFactorization`, the input that turns two successive
blowups into one.

As a statement it is what one gets by specialising
`DCAG.AlgebraicGeometry.RelativeProjGradedIdeal.exists_finiteType_presentation_supp`, Tag 0803,
to the Rees algebra `⨁ₙ Iⁿ`, whose relative Proj is the blowup: the degree-`d` submodule `ℱ` of
the tag becomes the ideal sheaf `J ≤ Iᵈ` and the quasi-compact open `U` of the base becomes the
complement of `Supp I ∪ b(Supp Z')`. It is not proved that way here. The proof delegates to
`DCAG.Blowup.exists_factorization_blowUp` of
`library/SchemeTheory/Divisors/SecondCentreFactorization.lean`, whose conclusion is this
existential verbatim, so that the predicate and `DCAG.Blowup.IsAdmissibleBlowup.comp` rest on
one proof body. -/
theorem secondCentreFactorization : DCAG.Blowup.SecondCentreFactorization.{u} :=
  fun I hI Z' hZ' ↦ DCAG.Blowup.exists_factorization_blowUp I hI Z' hZ'

end AlgebraicGeometry

end
