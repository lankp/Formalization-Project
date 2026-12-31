/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.FlatDimension.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DetectingBoundedBelow
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedTensorClosed

/-!
# Perfect complexes have finite flat dimension

A perfect object on a quasi-compact algebraic space has finite flat dimension.

## Main results

* `Perfectness.hasFiniteFlatDimension_of_perf`: Proposition 3.12, (1) ⇒ (2) (`prop:perfectness1` ⇒
  `prop:perfectness2`): on a quasi-compact algebraic space a perfect object has finite flat
  dimension.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}
    {E : D B S hS X}

namespace DCAG.Perfectness

/-- **Proposition 3.12, (1) ⇒ (2)** (`prop:perfectness1` ⇒ `prop:perfectness2`): on a
quasi-compact algebraic space a perfect object has finite flat dimension.  The two bounds are
AxiomMath's uniform bounds for `P ⊗^L -`, `P` perfect. -/
theorem hasFiniteFlatDimension_of_perf
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hE : Perf X E) : HasFiniteFlatDimension X E := by
  have hEq : Dqc X E := AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB X E hE
  refine ⟨hEq, fun A hA ↦ ?_⟩
  obtain ⟨⟨a, b, ha, hb⟩, hAq⟩ := (dbqc_iff A).1 hA
  obtain ⟨c, hc⟩ := AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedTensor_of_isPerfect hXqc E
    hE
  obtain ⟨m, hm⟩ := AlgebraicGeometry.Space.exists_isLE_smallEtaleDerivedTensor_of_isPerfect_of_isLE
    hXqc E hE A b hb
  exact (dbqc_iff _).2 ⟨⟨a + c, m, hc A a ha, hm⟩,
    AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor X E A hEq hAq⟩

end DCAG.Perfectness
