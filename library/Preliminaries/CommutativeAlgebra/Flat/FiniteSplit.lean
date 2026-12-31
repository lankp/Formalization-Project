/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.Tags.StacksAttribute
import Mathlib.Topology.Sheaves.Init
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.ENatToNat
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.NNRat.Floor
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
import Preliminaries.CommutativeAlgebra.UniversallyExact

/-!
# Finite faithfully flat algebras over a Noetherian ring are split

A faithfully flat ring homomorphism `R → A` has an `R`-linear left inverse if `R` is Noetherian and
`A` is finite and faithfully flat over `R`.

## Main results

* `Module.FaithfullyFlat.exists_comp_linearMap_eq_id`: the left inverse.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 05CK and 058L.

## Tags

faithfully flat, universally injective, split
-/

public section

universe u

/-- A finite faithfully flat algebra `A` over a Noetherian ring `R` has an `R`-linear map `A ⟶ R`
which is a left inverse of `R ⟶ A` ([Stacks, Tags 05CK and 058L]). -/
theorem Module.FaithfullyFlat.exists_comp_linearMap_eq_id (R : Type u) [CommRing R]
    [IsNoetherianRing R] (A : Type u) [CommRing A] [Algebra R A] [Module.Finite R A]
    [Module.FaithfullyFlat R A] : ∃ ρ : A →ₗ[R] R, ρ ∘ₗ Algebra.linearMap R A = LinearMap.id := by
  have hφ : (algebraMap R A).FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance
  have hu (Q : Type u) [AddCommGroup Q] [Module R Q] :
      Function.Injective ((Algebra.linearMap R A).rTensor Q) := by
    have h := faithfullyFlat_rTensor_injective (algebraMap R A) hφ (Q := Q)
    rwa [show (algebraMap R A).toAlgebra = ‹Algebra R A› from
      Algebra.algebra_ext _ _ fun _ ↦ rfl] at h
  have : Module.FinitePresentation R (A ⧸ LinearMap.range (Algebra.linearMap R A)) :=
    Module.finitePresentation_of_finite _ _
  let f₂ := (LinearMap.range (Algebra.linearMap R A)).mkQ
  have h : Function.Exact (Algebra.linearMap R A) f₂ := LinearMap.exact_map_mkQ_range _
  have hi : Function.Injective (Algebra.linearMap R A) := FaithfulSMul.algebraMap_injective R A
  have h₁ := (h.split_iff_forall_rTensor_injective hi (Submodule.mkQ_surjective _)).2 hu
  have h₂ : (Function.Injective (Algebra.linearMap R A) ∧ ∃ l, f₂ ∘ₗ l = LinearMap.id) ↔
      Function.Surjective f₂ ∧ ∃ l, l ∘ₗ Algebra.linearMap R A = LinearMap.id :=
    h.split_tfae'.out 1 2
  exact (h₂.1 ⟨hi, h₁⟩).2
