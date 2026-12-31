/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationBaseChange/Separable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TensorProduct
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Stability
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing

/-!
# Normality of the integral closure in the total ring of fractions

The integral closure of a reduced ring with finitely many minimal primes in its total ring of
fractions is a normal ring.

## Main results

* `isNormalRing_integralClosure_fractionRing_of_finite_minimalPrimes`

## References

* [Stacks Project, Tag 035P](https://stacks.math.columbia.edu/tag/035P)
* [Stacks Project, Tag 0C3M](https://stacks.math.columbia.edu/tag/0C3M)
* [Stacks Project, Tag 0C3N](https://stacks.math.columbia.edu/tag/0C3N)
-/

@[expose] public section

open scoped TensorProduct

universe u v w

/-- The integral closure of a reduced ring with finitely many minimal primes in its total ring of
fractions is a normal ring. -/
theorem isNormalRing_integralClosure_fractionRing_of_finite_minimalPrimes
    {A : Type*} [CommRing A] [IsReduced A] (hA : (minimalPrimes A).Finite) :
    IsNormalRing (integralClosure A (FractionRing A)) := by
  have : Finite (minimalPrimes A) := hA
  let _ : ∀ p : minimalPrimes A,
      Algebra A (integralClosure (A ⧸ (p : Ideal A)) (FractionRing (A ⧸ (p : Ideal A)))) :=
    fun p ↦
      ((algebraMap (A ⧸ (p : Ideal A))
        (integralClosure (A ⧸ (p : Ideal A)) (FractionRing (A ⧸ (p : Ideal A))))).comp
        (Ideal.Quotient.mk (p : Ideal A))).toAlgebra
  obtain ⟨e⟩ := minimalPrimes.integralClosure_fractionRing_algEquiv_pi_quotient hA
  refine IsNormalRing.congr e.symm.toRingEquiv (isNormalRing_pi fun p ↦ ?_)
  have : (p : Ideal A).IsPrime := p.2.1.1
  have := integralClosure.isIntegrallyClosedOfFiniteExtension (R := A ⧸ (p : Ideal A))
    (FractionRing (A ⧸ (p : Ideal A))) (L := FractionRing (A ⧸ (p : Ideal A)))
  exact IsNormalRing.of_isIntegrallyClosed _

end
