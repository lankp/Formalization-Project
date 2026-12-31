/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.WeakApproximability.SupportedApproximation
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.FinitelyGenerated

/-!
# Weak approximability of the derived category with supports of a ring

**[LP26], Corollary 1.2** (`cor:weak_approx_spaces`), affine base case, which is
[Nee24, Theorem 3.2(iv)] for `Spec A` and `Z = V(I)` with `I` finitely generated: the full
subcategory `D_{V(I)}(A)` of `D(A)`, AxiomMath's `Dualizing.PowerTorsionDerivedCategory A I hI`
(StacksFrontier, Stacks 0A6N), is weakly approximable ([LP26, Definition 2.1],
`def:weak_approx`), witnessed by the Koszul object `K(f₁, …, f_r)` of generators of `I`, the
standard `t`-structure and a bound that exists because this object is perfect.

## Main results

* `DCAG.WeakApproximability.Affine.exists_weakApproximationData_of_fg`: weak approximation
  data on `D_{V(I)}(A)` with the standard `t`-structure.

The equivalence with AxiomMath's `D_{qc,V(I)}(Spec A)` is
`DCAG.AlgebraicSpace.Affine.supportedComparison`
(`AlgebraicSpace/DerivedCategoriesOfSpaces/Affine/SupportedComparison.lean`), and the corollary for
algebraic
spaces is `DCAG.WeakApproximability.satisfiesWA_of_qcqs`.

## References

* [Nee24, Theorem 3.2(iv), Section 7]
* [LP26, Corollary 1.2, Definition 2.1]
-/

public section

namespace DCAG.WeakApproximability.Affine

open Dualizing (PowerTorsionDerivedCategory)

universe u

/-- **[LP26, Corollary 1.2], affine base case** (`cor:weak_approx_spaces`), which is
[Nee24, Theorem 3.2(iv)] for `Spec A` and `Z = V(I)`: for a finitely generated ideal `I` of a
commutative ring `A`, the category `D_{V(I)}(A)` has weak approximation data whose `t`-structure is
the standard one.

The compactness of the generator and the envelopes are taken for direct sums indexed by
`Type (u + 1)`, the universe of the morphisms of this model of `D(A)`.  The direct sums of
[LP26] are those indexed by `Type u`;
`DCAG.WeakApproximability.exists_weakApproximationData_of_max` gives weak approximation data
for these from the ones here, with the same `t`-structure. -/
theorem exists_weakApproximationData_of_fg (A : Type u) [CommRing A] (I : Ideal A)
    (hI : I.FG) :
    ∃ W : WeakApproximationData.{u + 1} (PowerTorsionDerivedCategory.{u, u} A I hI),
      W.t = powerTorsionStandardTStructure A I hI := by
  obtain ⟨r, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hI
  subst hf
  obtain ⟨W, -, hW⟩ := exists_weakApproximationData_supportedKoszul f
  exact ⟨W, hW⟩

/-! ### Non-vacuity

The only hypothesis is that the ideal is finitely generated; the examples below are a principal and
a non-principal closed subset. -/

/-- `Z = V(2) ⊆ Spec ℤ`. -/
example : IsWeaklyApproximable.{1} (PowerTorsionDerivedCategory.{0, 0} ℤ (Ideal.span {2})
    (Ideal.fg_span_singleton 2)) :=
  (isWeaklyApproximable_iff _).mpr ⟨(exists_weakApproximationData_of_fg _ _ _).choose⟩

/-- `Z = V(x, y) ⊆ Spec ℤ[x, y]` (the ideal `(x, y)` is not principal). -/
example : IsWeaklyApproximable.{1} (PowerTorsionDerivedCategory.{0, 0} (MvPolynomial (Fin 2) ℤ)
    (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1})
    (show (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}).FG from
      Submodule.fg_span (Set.toFinite _))) :=
  (isWeaklyApproximable_iff _).mpr ⟨(exists_weakApproximationData_of_fg _ _ _).choose⟩

end DCAG.WeakApproximability.Affine
