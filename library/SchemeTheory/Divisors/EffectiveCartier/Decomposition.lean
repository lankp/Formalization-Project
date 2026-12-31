/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/Decomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.EffectiveCartier.StalkwiseRegular
public import SchemeTheory.Divisors.EffectiveCartier.Difference
public import SchemeTheory.Divisors.EffectiveCartier.CodimensionOne
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
public import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import SchemeTheory.Divisors.NonZeroDivisorNowhereDense

/-!
# The support of an effective Cartier divisor is nowhere dense

Let `X` be a scheme and `D ⊆ X` an effective Cartier divisor. The support of `D` is a nowhere dense
subset of `X`.

## Main results

* `AlgebraicGeometry.isNowhereDense_supportSet_of_isEffectiveCartierDivisor`: the support of an
  effective Cartier divisor on a scheme is nowhere dense
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Divisors TopologicalSpace

universe u v

namespace AlgebraicGeometry

/-- The support of an effective Cartier divisor on a scheme is nowhere dense. -/
theorem isNowhereDense_supportSet_of_isEffectiveCartierDivisor
    {X : Scheme.{u}} (I : X.IdealSheafData) (hI : IsEffectiveCartierDivisor I) :
    IsNowhereDense (I.supportSet : Set X) := by
  rw [IsNowhereDense, I.isClosed_supportSet.closure_eq]
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hxInt => ?_
  have hx : x ∈ I.supportSet := interior_subset hxInt
  obtain ⟨U, hU, hxU, f, hf, e, he⟩ :=
    (isEffectiveCartierDivisor_iff_affineLocal I).mp hI x hx
  have hideal : I.ideal ⟨U, hU⟩ = Ideal.span {f} := ideal_eq_quotient_of_chart I U hU _ e he
  have hmiss : ∀ z : X, z ∈ (U : Set X) → z ∈ I.supportSet → z ∉ X.basicOpen f := by
    intro z hzU hz
    have hzero := (I.mem_supportSet_iff_of_mem (U := ⟨U, hU⟩) hzU).mp hz
    rwa [hideal, X.zeroLocus_span, X.zeroLocus_singleton] at hzero
  have hsub : interior (I.supportSet : Set X) ∩ (U : Set X) ⊆ (U : Set X) \ X.basicOpen f :=
    fun z hz => ⟨hz.2, hmiss z hz.2 (interior_subset hz.1)⟩
  exact (isNowhereDense_sdiff_basicOpen_of_mem_nonZeroDivisors hU
    (isRegular_iff_mem_nonZeroDivisors.mp hf)).le (interior_maximal
      (hsub.trans subset_closure) (isOpen_interior.inter U.2) ⟨hxInt, hxU⟩)

end AlgebraicGeometry

end
