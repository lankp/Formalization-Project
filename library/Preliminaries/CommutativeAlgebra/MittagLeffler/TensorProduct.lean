/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/MittagLeffler/TensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.Presentation.Finite
public import Mathlib.Algebra.Module.Presentation.Tensor
public import Mathlib.Basic.Finite.Sum
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Defs
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

/-!
# Finite modules in a given universe

## Main results

* `DCAG.MittagLeffler.TensorProductStable.exists_finite_free_surjective`: a finite module is a
  quotient of a finite free module in the same universe.

## References

* [Stacks Project, Tag 059E](https://stacks.math.columbia.edu/tag/059E)
* [Stacks Project, Tag 05BS](https://stacks.math.columbia.edu/tag/05BS)
* [Stacks Project, Tag 05CN](https://stacks.math.columbia.edu/tag/05CN)
* [Stacks Project, Tag 05CP](https://stacks.math.columbia.edu/tag/05CP)
-/

@[expose] public section

universe u v w

namespace DCAG.MittagLeffler.TensorProductStable

open scoped TensorProduct

variable {R : Type u} [CommRing R]

/-- A finite module in `Type v` over a `v`-small ring is a quotient of a finite free module that
also lives in `Type v`, given with a basis indexed by `Fin n`. -/
theorem exists_finite_free_surjective [Small.{v} R] (P : Type v) [AddCommGroup P]
    [Module R P] [Module.Finite R P] :
    ∃ (n : ℕ) (F : Type v) (_ : AddCommGroup F) (_ : Module R F) (_ : Module.Basis (Fin n) R F)
      (π : F →ₗ[R] P), Function.Surjective π := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R P
  exact ⟨n, Shrink.{v} (Fin n → R), inferInstance, inferInstance,
    (Pi.basisFun R (Fin n)).map (Shrink.linearEquiv R (Fin n → R)).symm,
    π ∘ₗ (Shrink.linearEquiv R (Fin n → R)).toLinearMap,
    hπ.comp (Shrink.linearEquiv R (Fin n → R)).surjective⟩

end DCAG.MittagLeffler.TensorProductStable

open scoped TensorProduct
