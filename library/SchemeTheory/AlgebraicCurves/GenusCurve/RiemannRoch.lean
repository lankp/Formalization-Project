/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/RiemannRoch.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, texts, proofs.
-/
module

public import SchemeTheory.AlgebraicCurves.GenusCurve.CohomologyComparison
public import SchemeTheory.AlgebraicCurves.LinearSeries
public import SchemeTheory.AlgebraicCurves.VanishingResults.DualizingExtension
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.Varieties.AmpleDegreeCriterion.CurveInputs
public import SchemeTheory.Varieties.CurveEulerBridge.Basic
public import SchemeTheory.Varieties.EulerCharTruncation.Basic

/-!
# Riemann-Roch on a curve in terms of the genus

Let $k$ be a field and $X$ a proper scheme over $k$ of dimension at most one with
$H^0(X, \mathcal{O}_X) = k$, let $g$ be its genus `AlgebraicGeometry.genus`, and let $\deg$ be the
degree `AlgebraicGeometry.curveDegree` of a finite locally free module,
`AlgebraicGeometry.invertibleCurveDegree` for an invertible one.

## Main results

* `AlgebraicGeometry.finrank_cohomologyOverField_one_unit_eq_genus`:
  $\dim_k H^1(X, \mathcal{O}_X) = g$.
* `AlgebraicGeometry.eulerCharacteristic_unit_eq_one_sub_genus`: $\chi(X, \mathcal{O}_X) = 1 - g$.
* `AlgebraicGeometry.eulerCharacteristic_eq_curveDegree_add_genus`:
  $\chi(X, \mathcal{E}) = \deg \mathcal{E} + r(1 - g)$ for $\mathcal{E}$ finite locally free of
  rank $r$.
* `AlgebraicGeometry.eulerCharacteristic_eq_invertibleCurveDegree_add_genus`:
  $\chi(X, \mathcal{L}) = \deg \mathcal{L} + 1 - g$ for $\mathcal{L}$ invertible.
* `AlgebraicGeometry.finrank_sub_finrank_eq_invertibleCurveDegree_add_genus`:
  $\dim H^0(X, \mathcal{L}) - \dim H^1(X, \mathcal{L}) = \deg \mathcal{L} + 1 - g$.

## Implementation notes

$H^0(X, \mathcal{O}_X) = k$ is the condition that the ring homomorphism
`(Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop` is an isomorphism.

## References

* [Stacks Project, Tag 0BY7](https://stacks.math.columbia.edu/tag/0BY7)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 0BRZ](https://stacks.math.columbia.edu/tag/0BRZ)
* [Stacks Project, Tag 02UZ](https://stacks.math.columbia.edu/tag/02UZ)
-/

@[expose] public noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

open DCAG.AlgebraicGeometry.CurveEulerBridge

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The genus is the dimension of `H¹(X, 𝒪_X)`, taken as `cohomologyOverField`. -/
theorem finrank_cohomologyOverField_one_unit_eq_genus :
    Module.finrank k (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 1) =
      genus f :=
  (structureSheafCohomologyIsoCohomologyOverField k f 1).toLinearEquiv.finrank_eq.symm

/-- **`χ(X, 𝒪_X) = 1 - g`** for a proper scheme `X` of dimension at most one over a field `k`
with `H⁰(X, 𝒪_X) = k`. -/
theorem eulerCharacteristic_unit_eq_one_sub_genus [IsProper f]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (hdim : topologicalKrullDim X ≤ 1) :
    letI := isCoherent_unit k f
    eulerCharacteristic k f (SheafOfModules.unit X.ringCatSheaf) = 1 - (genus f : ℤ) := by
  refine (finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero k f _
    fun _ hm ↦ isZero_cohomologyOverField_of_topologicalKrullDim_le k f _ (d := 1) hdim hm).trans ?_
  rw [finrank_cohomologyOverField_unit_zero_eq_one, finrank_cohomologyOverField_one_unit_eq_genus]
  simp

/-- **Riemann-Roch for a finite locally free module.** If `H⁰(X, 𝒪_X) = k` and `ℰ` is finite locally
free of rank `r`, then `χ(X, ℰ) = deg(ℰ) + r(1 - g)`. -/
theorem eulerCharacteristic_eq_curveDegree_add_genus [IsProper f]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (hdim : topologicalKrullDim X ≤ 1)
    (E : X.Modules) (r : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E r] :
    letI := DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank k f E r
    eulerCharacteristic k f E = curveDegree k f hdim E r + r * (1 - (genus f : ℤ)) := by
  have := isCoherent_unit k f
  have := DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank k f E r
  rw [curveDegree_eq_eulerCharacteristic_sub, eulerCharacteristic_unit_eq_one_sub_genus k f hdim]
  ring

/-- **Riemann-Roch for an invertible module.** If `H⁰(X, 𝒪_X) = k`, then
`χ(X, ℒ) = deg(ℒ) + 1 - g`. -/
theorem eulerCharacteristic_eq_invertibleCurveDegree_add_genus [IsProper f]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (hdim : topologicalKrullDim X ≤ 1)
    (L : X.Modules) [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    letI := DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank k f L 1
    eulerCharacteristic k f L = invertibleCurveDegree k f hdim L + 1 - (genus f : ℤ) := by
  rw [invertibleCurveDegree_eq_curveDegree,
    eulerCharacteristic_eq_curveDegree_add_genus k f hdim L 1]
  push_cast
  ring

/-- **Riemann-Roch for an invertible module, with the dimensions of the cohomology.** If
`H⁰(X, 𝒪_X) = k`, then `dim_k H⁰(X, ℒ) - dim_k H¹(X, ℒ) = deg(ℒ) + 1 - g`. -/
theorem finrank_sub_finrank_eq_invertibleCurveDegree_add_genus [IsProper f]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (hdim : topologicalKrullDim X ≤ 1)
    (L : X.Modules) [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    (Module.finrank k (cohomologyOverField k f L 0) : ℤ) -
        (Module.finrank k (cohomologyOverField k f L 1) : ℤ) =
      invertibleCurveDegree k f hdim L + 1 - (genus f : ℤ) := by
  rw [← eulerCharacteristic_eq_invertibleCurveDegree_add_genus k f hdim L,
    eulerCharacteristic_eq_finsum,
    finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero k f L
    fun _ hm ↦ isZero_cohomologyOverField_of_topologicalKrullDim_le k f L (d := 1) hdim hm]

end AlgebraicGeometry

end
