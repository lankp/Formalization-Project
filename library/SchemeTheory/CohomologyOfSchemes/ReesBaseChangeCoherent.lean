/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesBaseChangeCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ReesComapLocallySurjective
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecQcohEquivalence.FiniteType

/-!
# Coherence of the module on the relative spectrum of the Rees algebra

Let `X` be proper over `Spec A` with `A` Noetherian, and `M` a quasi-coherent graded module of
finite type over `⨁ₙ (I 𝒪_X)ⁿ` without negative pieces.  The module `F'` on the relative spectrum of
this algebra with direct image `⨁ₙ Mₙ` is coherent.

## Main results

* `isFiniteType_reesBaseChangeModule`, `isCoherent_reesBaseChangeModule`: `F'` is of finite type,
  and coherent.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01SB, 01XZ, 0897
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

/-- The module `F'` is of finite type. -/
theorem isFiniteType_reesBaseChangeModule
    (hqc : ∀ n : ℤ, (pieceModule M n).IsQuasicoherent)
    (hft : M.IsFiniteType)
    (hneg : ∀ n : ℤ, n < 0 → IsZero (M.piece n : X.left.Modules)) :
    (reesBaseChangeModule I X M hqc hneg).IsFiniteType :=
  isFiniteType_inverse_obj (DCAG.Blowup.reesAlgebraSheaf (baseIdealSheaf A I X.hom))
    (reesTotalQcoh I X M hqc hneg) (isFiniteType_ungradedSheaf I X M hft)

/-- The module `F'` is coherent. -/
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
