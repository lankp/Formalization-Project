/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/OrderOfVanishing/ResidualCokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Tactic
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# The order of a determinant whose cokernel is a residue-field vector space

Let `A` be a discrete valuation ring with residue field `κ` and let `T` be an `r × r` matrix
over `A` whose cokernel `A^r ⧸ T·A^r` is annihilated by the maximal ideal and has length at most
`s`.  Then `det T ≠ 0` and the order of vanishing `ord_A(det T) = length_A (A ⧸ (det T))` is at
most `min s r`; when the cokernel is exactly `κ^⊕ s` the order is exactly `s` and `s ≤ r`.

This is the discrete-valuation-ring computation behind the bound `k ≤ min(s, r)` of Tag 0B3T.
In that proof one is given a right exact sequence `M → M' → N → 0` of finite `A`-modules with
`M`, `M'` of generic rank `r` and `N ≅ κ^⊕ s`, and the comparison map of determinant line
bundles is the determinant of the induced map `M ⧸ tors → M' ⧸ tors` of free modules of rank
`r`; `length_span_det_torsionQuotient_le_min` is exactly that statement.

## Implementation notes

The residue field kills the cokernel, so a uniformizer `ϖ` satisfies `ϖ·A^r ⊆ T·A^r`; writing
preimages of `ϖ·eᵢ` as the columns of a matrix `S` gives `T · S = ϖ · 1` and hence
`det T · det S = ϖ^r`.  Nonvanishing of the determinant and the bound by `r` both come from that
identity, through the additivity `length_span_mul` of `length (A ⧸ (·))` under multiplication,
while the bound by `s` is the cokernel-length identity `matrix_cokerLen_eq_spanLen` of Tag 02QH.

For the module-level statement the bases of `M ⧸ tors` and `M' ⧸ tors` indexed by `Fin r` are
taken as data: over a discrete valuation ring such a basis exists exactly when the generic rank
of the module is `r`, and the determinant of the induced map is only defined relative to a
choice of bases.  Its order of vanishing does not depend on that choice, the two determinants
differing by a unit, and the bound is stated for every choice.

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

/-! ### The induced map on torsion-free quotients

The algebraic reformulation of Tag 0B3T over a discrete valuation ring: a right exact sequence
`M → M' → N → 0` of finite modules with `N ≅ κ^⊕ s`, in which `M` and `M'` have generic rank
`r`, induces a map of free modules of rank `r` on the torsion-free quotients whose determinant
has order of vanishing at most `min(s, r)`.
-/

end DCAG.OrderOfVanishing

end
