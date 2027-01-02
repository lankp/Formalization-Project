/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/FiniteBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Completion commutes with finite base change over a local ring

Let `A` be a Noetherian local ring and `A'` a local ring, finite over `A` along a local
homomorphism. Then `A' ⊗[A] A^` is the completion of `A'`.

## Main results

* `IsLocalRing.isLocalization_atPrime_maximalIdeal`: a local ring is its own localization at the
  maximal ideal.
* `IsLocalRing.instUniquePrimesOverMaximalIdeal`: a local ring that is integral over a local ring
  has one prime over the maximal ideal.

## References

* [The Stacks Project, Tag 07N9](https://stacks.math.columbia.edu/tag/07N9)
* [The Stacks Project, Tag 0394](https://stacks.math.columbia.edu/tag/0394)
-/

@[expose] public section

open scoped TensorProduct

open IsLocalRing

namespace IsLocalRing

/-- A local ring is its own localization at its maximal ideal. -/
theorem isLocalization_atPrime_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] :
    IsLocalization.AtPrime R (maximalIdeal R) :=
  IsLocalization.self fun _ hx ↦ notMem_maximalIdeal.mp hx

/-- A local ring that is integral over a local ring has exactly one prime over the maximal ideal. -/
noncomputable instance instUniquePrimesOverMaximalIdeal (A A' : Type*) [CommRing A] [CommRing A']
    [IsLocalRing A] [IsLocalRing A'] [Algebra A A'] [IsLocalHom (algebraMap A A')]
    [Algebra.IsIntegral A A'] :
    Unique ((maximalIdeal A).primesOver A') where
  default := ⟨maximalIdeal A', inferInstance, inferInstance⟩
  uniq := by
    rintro ⟨P, hPprime, hPover⟩
    have : P.IsPrime := hPprime
    have hmax : P.IsMaximal := by
      refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) P ?_
      rw [← Ideal.LiesOver.over (p := maximalIdeal A) (P := P)]
      infer_instance
    exact Subtype.ext (eq_maximalIdeal hmax)

end IsLocalRing
