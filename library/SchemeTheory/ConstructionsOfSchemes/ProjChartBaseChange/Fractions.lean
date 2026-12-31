/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjChartBaseChange/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Fractions with a common denominator

## Main results

* `DCAG.AlgebraicGeometry.ProjChartBaseChange.awayMk_congr`: homogeneous fractions with one
  denominator and equal numerators agree.
-/

public section

open HomogeneousLocalization

namespace DCAG.AlgebraicGeometry.ProjChartBaseChange

variable {ι B τ : Type*} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] [AddCommMonoid ι]
  [DecidableEq ι] (ℬ : ι → τ) [GradedRing ℬ] {f : B} {d : ι} (hf : f ∈ ℬ d)

/-- Two fractions `x / f ^ n` and `y / f ^ n` of degree zero agree if `x = y`. -/
public theorem awayMk_congr (n : ℕ) {x y : B} (hx : x ∈ ℬ (n • d)) (hy : y ∈ ℬ (n • d))
    (h : x = y) : Away.mk ℬ hf n x hx = Away.mk ℬ hf n y hy := by
  subst h
  rfl

end DCAG.AlgebraicGeometry.ProjChartBaseChange

end
