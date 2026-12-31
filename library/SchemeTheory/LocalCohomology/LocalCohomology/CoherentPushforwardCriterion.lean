/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LocalCohomology/CoherentPushforwardCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterionEssFPBase
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.FaithfullyFlatDescent
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import Mathlib.RingTheory.PicardGroup

/-!
# Local rings of depth at least one

## Main results

* `DCAG.LocalCohomology.one_le_depth_of_isSMulRegular`: a finite nonzero module over a local ring
  has depth at least one if an element of the maximal ideal is regular on it.
* `DCAG.LocalCohomology.one_le_depth_of_maximalIdeal_ne_bot`: a local domain that is not a field has
  depth at least one.

## References

* [Stacks Project, Tag 00LI](https://stacks.math.columbia.edu/tag/00LI)
-/

public section

open IsLocalRing

namespace DCAG.LocalCohomology

/-- A finite nonzero module over a local ring has depth at least one if an element of the maximal
ideal is regular on it. -/
theorem one_le_depth_of_isSMulRegular {A : Type*} [CommRing A] [IsLocalRing A] {M : Type*}
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Nontrivial M] {a : A}
    (ha : a ∈ maximalIdeal A) (hreg : IsSMulRegular M a) :
    1 ≤ Module.depth A (maximalIdeal A) M := by
  have hmem : ∀ r ∈ [a], r ∈ maximalIdeal A := by simpa using ha
  have hseq : RingTheory.Sequence.IsRegular M [a] :=
    .of_isWeaklyRegular_of_mem_maximalIdeal M hmem
      ((RingTheory.Sequence.isWeaklyRegular_singleton_iff M a).mpr hreg)
  rw [Module.depth]
  split_ifs with h
  · exact le_top
  · exact le_iSup₂_of_le [a] ⟨hmem, hseq⟩ (by simp)

/-- A local domain that is not a field has depth at least one. -/
theorem one_le_depth_of_maximalIdeal_ne_bot {A : Type*} [CommRing A] [IsDomain A]
    [IsLocalRing A] (h : maximalIdeal A ≠ ⊥) :
    1 ≤ Module.depth A (maximalIdeal A) A := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact one_le_depth_of_isSMulRegular ha fun _ _ hbc ↦ mul_left_cancel₀ ha0 hbc

end DCAG.LocalCohomology
