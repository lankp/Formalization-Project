/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationBaseChange/Separable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TensorProduct
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Stability
public import Preliminaries.Tags.StacksAttribute

/-!
# Normalization and a separable extension of the ground field

Let `A` be a reduced ring with finitely many minimal primes and let `A'` be the integral closure
of `A` in its total ring of fractions.  For a separable extension `K/k` of the ground field,
`K ⊗[k] A'` is again normal, and hence reduced.

Normality of `K ⊗[k] A'` is the step of the separable half of Tag 0C3N that forces
`K ⊗[k] A'` to be the integral closure of `K ⊗[k] A` in the total ring of fractions of
`K ⊗[k] A`; that identification itself is not proved here.  The scheme-level comparison
morphism of Tag 0C3N is built in
`SchemeTheory.Varieties.NormalizationBaseChange.Basic`.

## Main results

* `isNormalRing_integralClosure_fractionRing_of_finite_minimalPrimes`: the integral closure of a
  reduced ring with
  finitely many minimal primes in its total ring of fractions is normal.

## References

* [Stacks Project, Tag 0C3M](https://stacks.math.columbia.edu/tag/0C3M)
* [Stacks Project, Tag 0C3N](https://stacks.math.columbia.edu/tag/0C3N)
-/

@[expose] public section

open scoped TensorProduct

universe u v w

/-! ### Normality of the integral closure in the total ring of fractions -/

/-- The integral closure of a domain in its fraction field is integrally closed. -/
theorem isIntegrallyClosed_integralClosure_of_isDomain
    (R : Type*) [CommRing R] [IsDomain R] (F : Type*) [Field F] [Algebra R F]
    [IsFractionRing R F] : IsIntegrallyClosed (integralClosure R F) :=
  let : IsFractionRing (integralClosure R F) F :=
    Localization.subalgebra.instIsFractionRingSubtypeMemSubalgebra F (integralClosure R F)
  (IsIntegrallyClosed.integralClosure_eq_bot_iff F).mp integralClosure_idem

/-- The integral closure of a reduced ring with finitely many minimal primes in its total ring of
fractions is a normal ring.  It is a finite product of integral closures of domains in their
fraction fields (Tag 035P), each of which is a normal domain.

The name carries the `_of_finite_minimalPrimes` suffix because the plain name
`isNormalRing_integralClosure_fractionRing` is already taken, in the **root namespace**, by
`StacksFrontier/AlgebraicGeometry/Variety/DeltaInvariant/Normalization.lean` (which carries
`@[stacks 0C3S "normality"]` and assumes `[IsNoetherianRing A]`).  Co-importing the two files
without this rename is an ambiguity error, which is what regenerating the library's import list
exposed.  This statement is **strictly more general** than the tagged one -- finitely many minimal
primes rather than Noetherian -- so the tagged one is derivable from it via
`minimalPrimes.finite_of_isNoetherianRing`. -/
theorem isNormalRing_integralClosure_fractionRing_of_finite_minimalPrimes
    {A : Type*} [CommRing A] [IsReduced A] (hA : (minimalPrimes A).Finite) :
    IsNormalRing (integralClosure A (FractionRing A)) := by
  have : Finite (minimalPrimes A) := hA
  -- The `A`-algebra structures on the factors are the ones fixed in the statement of Tag 035P(3).
  let _ : ∀ p : minimalPrimes A,
      Algebra A (integralClosure (A ⧸ (p : Ideal A)) (FractionRing (A ⧸ (p : Ideal A)))) :=
    fun p =>
      ((algebraMap (A ⧸ (p : Ideal A))
        (integralClosure (A ⧸ (p : Ideal A)) (FractionRing (A ⧸ (p : Ideal A))))).comp
        (Ideal.Quotient.mk (p : Ideal A))).toAlgebra
  obtain ⟨e⟩ := minimalPrimes.integralClosure_fractionRing_algEquiv_pi_quotient hA
  refine IsNormalRing.congr e.symm.toRingEquiv (isNormalRing_pi fun p ↦ ?_)
  have : (p : Ideal A).IsPrime := p.2.1.1
  have := isIntegrallyClosed_integralClosure_of_isDomain (A ⧸ (p : Ideal A))
    (FractionRing (A ⧸ (p : Ideal A)))
  exact IsNormalRing.of_isIntegrallyClosed _

end
