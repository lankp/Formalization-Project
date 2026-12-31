/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.RingTheory.Radical.NatInt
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
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZero
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.ScalarRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.ExistsUnique
public import Preliminaries.CommutativeAlgebra.Ideal.Maps
public import Preliminaries.DividedPowerAlgebra.TateResolution.TateColimitResolution

/-!
# The presentation of an algebra by the polynomial ring in no variables

AxiomMath's resolutions of an $R$-algebra $S$ are built over a surjection from a polynomial ring
$R[x_i]$, read on its copy `resolutionCoefficientRing R S σ` in the universe of the resolution.
For a quotient $S$ of $R$ the polynomial ring in no variables serves: it consists of the
constants, and its map to $S$ is the structure map.

## Main definitions

* `DividedPowers.TateResolution.emptyPresentation`: the presentation of an `R`-algebra by the
  polynomial ring over `R` in no variables.

## Main results

* `DividedPowers.TateResolution.algebraMap_resolutionCoefficientRing_bijective`: the polynomial
  ring in no variables consists of the constants.
* `DividedPowers.TateResolution.span_range_algebraMap_eq_ker_emptyPresentation`: generators
  of the kernel of `R → S` generate the kernel of the presentation.

## Tags

Tate resolution, polynomial ring, presentation
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

section CoefficientRing

variable {R : Type u} {S : Type v} {σ : Type w} [CommRing R]

/-- The structure map of the copy of the polynomial ring in the universe of the resolution is
the inclusion of the constants. -/
theorem algebraMap_resolutionCoefficientRing (r : R) :
    algebraMap R (resolutionCoefficientRing R S σ) r =
      (resolutionCoefficientEquiv R S σ).symm (MvPolynomial.C r) :=
  ((resolutionCoefficientEquiv R S σ).symm.commutes r).symm

/-- The polynomial ring in no variables consists of the constants. -/
theorem algebraMap_resolutionCoefficientRing_bijective [IsEmpty σ] :
    Function.Bijective (algebraMap R (resolutionCoefficientRing R S σ)) := by
  have h : ⇑(algebraMap R (resolutionCoefficientRing R S σ)) =
      (resolutionCoefficientEquiv R S σ).symm ∘ MvPolynomial.C :=
    funext algebraMap_resolutionCoefficientRing
  rw [h]
  exact (resolutionCoefficientEquiv R S σ).symm.bijective.comp
    ⟨MvPolynomial.C_injective σ R, MvPolynomial.C_surjective σ⟩

end CoefficientRing

section EmptyPresentation

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- The presentation of an `R`-algebra `S` by the polynomial ring over `R` in no variables: the
structure map of `S`. -/
noncomputable def emptyPresentation : MvPolynomial PEmpty.{u + 1} R →ₐ[R] S :=
  MvPolynomial.aeval PEmpty.elim

variable {R S}

/-- If the structure map of `S` is surjective, so is the presentation of `S` by the polynomial
ring in no variables. -/
theorem emptyPresentation_surjective (hS : Function.Surjective (algebraMap R S)) :
    Function.Surjective (emptyPresentation R S) := by
  intro x
  obtain ⟨r, rfl⟩ := hS x
  exact ⟨algebraMap R _ r, (emptyPresentation R S).commutes r⟩

/-- A family generating the kernel of the structure map of `S` generates the kernel of the
presentation of `S` by the polynomial ring in no variables. -/
theorem span_range_algebraMap_eq_ker_emptyPresentation {J : Type*} {t : J → R}
    (ht : Ideal.span (Set.range t) = RingHom.ker (algebraMap R S)) :
    Ideal.span (Set.range fun j ↦
        algebraMap R (resolutionCoefficientRing R S PEmpty.{u + 1}) (t j)) =
      RingHom.ker (resolutionPresentation (emptyPresentation R S)) := by
  refine Ideal.span_range_eq_ker_of_ker_comp_eq
    algebraMap_resolutionCoefficientRing_bijective.2
    (resolutionPresentation (emptyPresentation R S)).toRingHom ?_
  rw [ht]
  ext r
  rw [RingHom.mem_ker, RingHom.mem_ker, RingHom.comp_apply]
  exact Eq.congr_left ((resolutionPresentation (emptyPresentation R S)).commutes r)

end EmptyPresentation

end DividedPowers.TateResolution
