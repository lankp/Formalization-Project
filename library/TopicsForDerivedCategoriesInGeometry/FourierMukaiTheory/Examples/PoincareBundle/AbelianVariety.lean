/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.GroupoidSchemes.OverField.AbelianVariety
import SchemeTheory.AlgebraicCurves.PlaneCubic.Elliptic
import SchemeTheory.ConstructionsOfSchemes.PicardScheme.CurvePicard.JacobianDimension

/-!
# Abelian varieties of dimension one exist

Over every algebraically closed field there is an abelian variety of dimension one: the Jacobian of
a smooth plane cubic. So the statements on the Poincaré bundle of an abelian variety of dimension
one, as `DCAG.Examples.isEquivalenceOn_transformOver_poincareKernel` ([Lan26k, Example 5.3]), are
not empty.

## Main results

* `DCAG.Examples.exists_isAbelianVariety_topologicalKrullDim_eq_one`: the existence.

## References

* [Lan26k] Example 5.3.

## Tags

elliptic curve, Jacobian, abelian variety
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DCAG.Examples

universe u

variable {k : Type u} [Field k]

/-- **Over every algebraically closed field there is an abelian variety of dimension one**: the
Jacobian of a smooth plane cubic, whose dimension is the genus of the cubic (AxiomMath's
`exists_jacobian_data_abelianVarietyDimension_eq_genus` and
`WeierstrassCurve.genus_planeCubicToSpec`). -/
theorem exists_isAbelianVariety_topologicalKrullDim_eq_one [IsAlgClosed k] :
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A),
      AlgebraicGeometry.IsAbelianVariety k A ∧ topologicalKrullDim A.left = 1 := by
  classical
  let W := WeierstrassCurve.ofJ (0 : k)
  have := WeierstrassCurve.isCurve_planeCubicToSpec W
  have : SmoothOfRelativeDimension 1 (WeierstrassCurve.planeCubicToSpec W) :=
    WeierstrassCurve.smoothOfRelativeDimension_planeCubicToSpec W W.isUnit_Δ
  have : Smooth (WeierstrassCurve.planeCubicToSpec W) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨A, hA, hA', -, hd⟩ := DCAG.Zeta.exists_jacobian_data_abelianVarietyDimension_eq_genus
    (WeierstrassCurve.planeCubicToSpec W)
    (IsCurve.topologicalKrullDim_eq_one (f := WeierstrassCurve.planeCubicToSpec W)).le
  refine ⟨A, hA, hA', ?_⟩
  rw [DCAG.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension A, hd,
    WeierstrassCurve.genus_planeCubicToSpec]
  rfl

end DCAG.Examples
