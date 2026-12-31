/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/OrderOfVanishing/ResidualCokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The residue field as a module

The residue field of a local ring is annihilated by the maximal ideal and has length one.

## References

* [Stacks Project, Tag 0B3T](https://stacks.math.columbia.edu/tag/0B3T)
* [Stacks Project, Tag 02QH](https://stacks.math.columbia.edu/tag/02QH)
-/

@[expose] public section

open IsLocalRing

namespace DCAG.OrderOfVanishing

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- An element of the maximal ideal acts as zero on the residue field. -/
theorem smul_residueField_eq_zero {a : A} (ha : a ∈ maximalIdeal A) (c : ResidueField A) :
    a • c = 0 := by
  rw [Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff a).mpr ha, zero_mul]

/-- The residue field is a simple module over the ring, so it has length one. -/
theorem length_residueField : Module.length A (ResidueField A) = 1 := by
  have : IsSimpleModule A (ResidueField A) :=
    isSimpleModule_iff_quot_maximal.mpr
      ⟨maximalIdeal A, inferInstance, ⟨LinearEquiv.refl A (ResidueField A)⟩⟩
  exact Module.length_eq_one A (ResidueField A)

/-! ### The map of the quotients modulo torsion -/

end DCAG.OrderOfVanishing
