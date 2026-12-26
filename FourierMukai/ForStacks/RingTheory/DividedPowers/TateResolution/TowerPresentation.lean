/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.RingTheory.DividedPowers.TateResolution.TowerPresentation.Presentation

/-!
# The variables of the presentation given by a mapping property

AxiomMath's `gradedDividedPowerPolynomialOfMappingProperty` presents an algebra with a family of
homogeneous variables and the mapping property of a free divided power algebra as a graded
divided power polynomial algebra.  This file records that the variables of the presentation are
the given family.

## Main results

* `DividedPowers.TateResolution.gradedDividedPowerPolynomialOfMappingProperty_indices`,
  `DividedPowers.TateResolution.gradedDividedPowerPolynomialOfMappingProperty_generator`: the
  index sets and the variables of the presentation.

## Tags

divided power polynomial algebra, mapping property
-/

public section

namespace DividedPowers.TateResolution

universe u v z

variable {R : Type u} {P : Type v} {C : Type z} [CommRing R] [Ring P] [Algebra R P] [Ring C]
  [Algebra R C] {Cᵢ : ℕ → Submodule R C} [GradedAlgebra Cᵢ] [IsStrictlyGradedComm Cᵢ]
  (δ : DividedPowerStructure Cᵢ) (ι : P →ₐ[R] C) {Jdx : ℕ → Type z} (T : (Σ n : ℕ, Jdx n) → C)
  [IsHomogeneousVariableFamily Cᵢ ι T] (hdeg : ∀ j : (Σ n : ℕ, Jdx n), T j ∈ Cᵢ (j.1 + 1))
  (hιinj : Function.Injective ι)
  (hfin : ∀ x : C, ∃ S : Finset (Σ n : ℕ, Jdx n), x ∈ finiteVariableStage δ ι T S)
  (hmap : HasVariableMappingProperty δ ι T)

/-- The index sets of the variables of the presentation given by a mapping property are those
of the given family. -/
@[simp]
theorem gradedDividedPowerPolynomialOfMappingProperty_indices :
    (gradedDividedPowerPolynomialOfMappingProperty δ ι T hdeg hιinj hfin hmap).indices = Jdx :=
  rfl

/-- The variables of the presentation given by a mapping property are the given family. -/
@[simp]
theorem gradedDividedPowerPolynomialOfMappingProperty_generator :
    (gradedDividedPowerPolynomialOfMappingProperty δ ι T hdeg hιinj hfin hmap).generator = T :=
  rfl

end DividedPowers.TateResolution
