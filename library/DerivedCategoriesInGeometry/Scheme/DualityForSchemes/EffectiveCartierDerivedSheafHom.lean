/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/EffectiveCartierDerivedSheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.LeftComparisonAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackNatTransAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaDerived
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import SchemeTheory.Divisors.CanonicalSectionRegular
public import SchemeTheory.Divisors.CanonicalSectionZeroScheme
public import SchemeTheory.Divisors.ConormalAlgebra.ReesPullback
public import SchemeTheory.Divisors.NormalSheaf
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import SchemeTheory.Divisors.ZeroSchemeExactSequence

/-!
# The normal exact sequence of an effective Cartier divisor

Let `i : D ⟶ X` be the closed immersion of an effective Cartier divisor.  The canonical section of
`𝒪_X(D)` gives an exact sequence `0 ⟶ 𝒪_X ⟶ 𝒪_X(D) ⟶ i_* i^* 𝒪_X(D) ⟶ 0`.

## Main definitions

* `DCAG.Divisors.normalShortComplex`: the sequence.
* `DCAG.Divisors.closedQuotient`: the closed immersion of `D` as a closed quotient morphism of
  ringed spaces.

## Main results

* `DCAG.Divisors.normalShortComplex_shortExact`: the sequence is exact, [Stacks, Tag 0C6K].

## References

* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite RingedSpaceModuleAdjunction

attribute [local instance] HasDerivedCategory.standard

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]

/-- The complex `0 ⟶ 𝒪_X ⟶ 𝒪_X(D) ⟶ i_* i^* 𝒪_X(D) ⟶ 0` of an effective Cartier divisor `D`:
multiplication by the canonical section, followed by the unit of the adjunction `i^* ⊣ i_*`. -/
def normalShortComplex : ShortComplex X.Modules :=
  ShortComplex.mk ((divisorSheaf D).unitHomEquiv.symm (canonicalSection' D))
    ((Scheme.Modules.pullbackPushforwardAdjunction D.subschemeι).unit.app (divisorSheaf D))
    (by
      have h := AlgebraicGeometry.section_comp_unit_zeroScheme_eq_zero X (divisorSheaf D)
        (canonicalSection' D)
      rw [zeroScheme_canonicalSection D] at h
      exact h)

/-- The normal sequence `0 ⟶ 𝒪_X ⟶ 𝒪_X(D) ⟶ i_* i^* 𝒪_X(D) ⟶ 0` of an effective Cartier divisor is
exact ([Stacks, Tag 0C6K]). -/
theorem normalShortComplex_shortExact : (normalShortComplex D).ShortExact := by
  have h := AlgebraicGeometry.shortExact_zeroScheme_of_isRegularSection X (divisorSheaf D)
    (canonicalSection' D) (canonicalSection_isRegular D)
  rw [zeroScheme_canonicalSection D] at h
  exact h.2

/-- The closed immersion of an effective Cartier divisor as a closed quotient morphism of ringed
spaces. -/
abbrev closedQuotient : ClosedQuotientMorphismOfRingedSpaces.{u} :=
  DCAG.ClosedImmersion.closedQuotientOfClosedImmersion D.subschemeι

end DCAG.Divisors
