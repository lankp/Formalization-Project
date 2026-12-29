/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesBaseChangeCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ReesComapLocallySurjective
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecQcohEquivalence.FiniteType
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic

/-!
# `F'` is coherent, and `h0897` is down to the `B`-linear comparison

[Stacks, Tag 0897]'s proof base-changes to `X' = Spec_X(⨁ₙ ℐⁿ)` and uses there a **coherent**
`𝒪_{X'}`-module `F'` with `π_* F' ≅ ⨁ₙ Mₙ`.  That module is
`DCAG.Cohomology.FormalFunctions.reesBaseChangeModule`, and
`DCAG.Cohomology.FormalFunctions.isQuasicoherent_reesBaseChangeModule` gave only its
quasi-coherence.  This file proves it is **coherent**, so that [Stacks, Tag 02O8]'s hypothesis
`h0897` loses the coherence hypothesis of
`DCAG.Cohomology.FormalFunctions.isCohomologyReesFiniteOfGradedModule_of_isCoherent` and is
left with the `B`-linear comparison `cmp` alone.

## Main results

* `DCAG.Cohomology.FormalFunctions.isFiniteType_reesBaseChangeModule`: **`F'` is of finite
  type.**
* `DCAG.Cohomology.FormalFunctions.isCoherent_reesBaseChangeModule`: **`F'` is coherent.**

## Implementation notes

The three steps between [Stacks, Tag 0897]'s finiteness hypothesis on `M` and coherence of `F'`
are now all in place:

* finite type of the total module `⨁ₙ Mₙ` over `⨁ₙ ℐⁿ` is
  `DCAG.Cohomology.FormalFunctions.isFiniteType_ungradedSheaf`;
* its transport across [Stacks, Tag 01SB] is
  `DCAG.AffineAlgebraEquivalence.isFiniteType_inverse_obj`, which rests on the `𝓐`-analogue of
  [Stacks, Tag 01PB] proved in
  `SchemeTheory.ConstructionsOfSchemes.QcohOverAlgebra.AffineSections`;
* local Noetherianness of `X'` is
  `DCAG.Cohomology.FormalFunctions.isLocallyNoetherian_reesRelativeSpec`.

[Stacks, Tag 01XZ]
(`DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType`)
then applies.

No `@[stacks]` attribute: [Stacks, Tag 0G7X] is still conditional, on `cmp`, and the tag gets no
site until that chain is unconditional.

## References

* [Stacks Project, Tag 0897](https://stacks.math.columbia.edu/tag/0897)
* [Stacks Project, Tag 02O8](https://stacks.math.columbia.edu/tag/02O8)
* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.RelativeSpec DCAG.AffineAlgebraEquivalence
open DCAG.AlgebraicGeometry.GradedProperCohomology

universe u

namespace DCAG.Cohomology.FormalFunctions

noncomputable section

variable {A : Type u} [CommRing A] (I : Ideal A) (X : Over (Spec (.of A)))
  (M : SheafOfModules.GradedModule.{u, u, u} (baseReesAlgebra I X))

/-- **`F'` is of finite type.**  Its direct image is the total module `⨁ₙ Mₙ`, of finite type
over `⨁ₙ ℐⁿ` by [Stacks, Tag 0897]'s own hypothesis on `M`, and finite type transports across
[Stacks, Tag 01SB]. -/
theorem isFiniteType_reesBaseChangeModule
    (hqc : ∀ n : ℤ, (pieceModule M n).IsQuasicoherent)
    (hft : M.IsFiniteType)
    (hneg : ∀ n : ℤ, n < 0 → IsZero (M.piece n : X.left.Modules)) :
    (reesBaseChangeModule I X M hqc hneg).IsFiniteType :=
  isFiniteType_inverse_obj (DCAG.Blowup.reesAlgebraSheaf (baseIdealSheaf A I X.hom))
    (reesTotalQcoh I X M hqc hneg) (isFiniteType_ungradedSheaf I X M hft)

/-- **`F'` is coherent**: quasi-coherent and of finite type on the locally Noetherian scheme
`X'`, which is [Stacks, Tag 01XZ]. -/
theorem isCoherent_reesBaseChangeModule [IsNoetherianRing A]
    (hX : AlgebraicGeometry.IsProper X.hom)
    (hqc : ∀ n : ℤ, (pieceModule M n).IsQuasicoherent)
    (hft : M.IsFiniteType)
    (hneg : ∀ n : ℤ, n < 0 → IsZero (M.piece n : X.left.Modules)) :
    (reesBaseChangeModule I X M hqc hneg).IsCoherent :=
  have : IsLocallyNoetherian (reesRelativeSpec I X).left :=
    isLocallyNoetherian_reesRelativeSpec I X hX
  have := isQuasicoherent_reesBaseChangeModule I X M hqc hneg
  have := isFiniteType_reesBaseChangeModule I X M hqc hft hneg
  DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType _

end

end DCAG.Cohomology.FormalFunctions

end
