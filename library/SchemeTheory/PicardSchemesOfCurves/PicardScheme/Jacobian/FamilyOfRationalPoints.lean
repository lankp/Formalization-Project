/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/FamilyOfRationalPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import SchemeTheory.PicardSchemesOfCurves.HilbertSymmetricPower
public import SchemeTheory.PicardSchemesOfCurves.HilbertAbelMap
public import SchemeTheory.PicardSchemesOfCurves.HilbertSchemeSmoothness
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank

/-!
# Hilbert families of points over an algebraically closed field

For a separated smooth relative curve `X` over a field `k`, the family `[x₁] + ⋯ + [xₙ]` of a
tuple of points is compatible with base change, and over an algebraically closed field every
degree-`d` Hilbert family over `Spec k` is of this form.

## Main results

* `DCAG.Hilbert.baseChange_familyOfPoints`: the base change of `[x₁] + ⋯ + [xₙ]` along
  `g` is `[g ≫ x₁] + ⋯ + [g ≫ xₙ]`.

## References

* [Stacks Project, Tag 0B9F](https://stacks.math.columbia.edu/tag/0B9F)
* [Stacks Project, Tag 0B9G](https://stacks.math.columbia.edu/tag/0B9G)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Hilbert

/-- **The family of a tuple of points is compatible with base change**: the base change of
`[x₁] + ⋯ + [xₙ]` along `g : T' ⟶ T` is `[g ≫ x₁] + ⋯ + [g ≫ xₙ]`. -/
theorem baseChange_familyOfPoints {S : Scheme.{u}} (X : Over S) [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] {T' T : Over S} (g : T' ⟶ T) {n : ℕ} (x : Fin n → (T ⟶ X)) :
    DCAG.Hilbert.baseChange X g (familyOfPoints X T x) =
      familyOfPoints X T' fun i => g ≫ x i := by
  refine HilbertFamily.ext ?_
  change (familyOfPoints X T x).ideal.comap (familyBaseChangeMap X g) = _
  rw [familyOfPoints_ideal, familyOfPoints_ideal, DCAG.IdealSheaf.comap_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := isClosedImmersion_pointGraph_of_isSeparated X _ (x i)
  exact pointIdeal_comap_familyBaseChangeMap X g _

end DCAG.Hilbert
