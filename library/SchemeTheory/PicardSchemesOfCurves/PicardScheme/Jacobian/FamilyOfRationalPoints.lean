/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/FamilyOfRationalPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.SymmetricPower
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.FamilyDivisor
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Smooth
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank

/-!
# The base change of a sum of points

Let $X$ be a separated scheme over $S$ that is smooth of relative dimension one. The Hilbert family
$[x_1] + \dots + [x_n]$ of morphisms $x_i : T \to X$ is compatible with base change.

## Main results

* `DCAG.Hilbert.baseChange_familyOfPoints`: the base change along $g$ of $[x_1] + \dots + [x_n]$ is
  $[x_1 g] + \dots + [x_n g]$.

## References

* [Stacks Project, Tag 0B9F](https://stacks.math.columbia.edu/tag/0B9F)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Hilbert

/-- The base change along $g : T' \to T$ of the family $[x_1] + \dots + [x_n]$ is the family
$[x_1 g] + \dots + [x_n g]$. -/
theorem baseChange_familyOfPoints {S : Scheme.{u}} (X : Over S) [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] {T' T : Over S} (g : T' ⟶ T) {n : ℕ} (x : Fin n → (T ⟶ X)) :
    baseChange X g (familyOfPoints X T x) = familyOfPoints X T' fun i ↦ g ≫ x i := by
  refine HilbertFamily.ext ?_
  rw [baseChange_ideal, familyOfPoints_ideal, familyOfPoints_ideal,
    DCAG.IdealSheaf.comap_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have := isClosedImmersion_pointGraph_of_isSeparated X _ (x i)
  exact pointIdeal_comap_familyBaseChangeMap X g _

end DCAG.Hilbert

end
