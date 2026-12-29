/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.EtaleSplitQuasiFiniteReduction
public import SchemeTheory.AlgebraicCurves.GenusOne.WeierstrassCurveExists
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.NonInducedUnit

/-!
# Example: a smooth proper curve in the big fppf site

Over every field `k` whose spectrum lies in the big fppf site there is an object of the site that is
a smooth proper curve over `k`: a plane cubic. So the hypotheses of
`DCAG.IntegralTransform.exists_adjunction_unit_ne` ([GL26, Example-Claim C.4]) are
satisfiable.

## Main results

* `DCAG.Examples.exists_isCurve_smooth_isProper_over_fieldObject`: a smooth proper curve
  over `Spec k` in the big fppf site: a smooth plane cubic (AxiomMath's
  `AlgebraicGeometry.ModuliEllipticCurves.Weierstrass.isCurve_projectionOf`), which lies in the
  site as it is of finite type over `Spec k`.

## References

* [GL26] Example-Claim C.4.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass DCAG.AlgebraicSpace

namespace DCAG.Examples

universe u

/-- **A smooth proper curve over `Spec k` in the big fppf site**: the plane cubic of an elliptic
curve over `k` (AxiomMath's `isCurve_projectionOf`,
`smoothOfRelativeDimension_projectionOf_of_isElliptic` and `isProper_projectionOf`), which lies in
the site as it is of finite type over `Spec k`. -/
theorem exists_isCurve_smooth_isProper_over_fieldObject {B : BigFppfSite.{u}} {S : Scheme.{u}}
    (hS : B.Contains S) {k : Type u} [Field k] (hk : B.Contains (Spec (.of k)))
    (σ : Spec (.of k) ⟶ S) :
    ∃ (T : BigFppfOver B S hS) (q : T ⟶ AlgebraicSpace.fieldObject hS hk σ),
      IsCurve k ((BigFppfOver.toScheme B S hS).map q ≫ 𝟙 (Spec (.of k))) ∧
        Smooth ((BigFppfOver.toScheme B S hS).map q ≫ 𝟙 (Spec (.of k))) ∧
          _root_.AlgebraicGeometry.IsProper
            ((BigFppfOver.toScheme B S hS).map q ≫ 𝟙 (Spec (.of k))) := by
  classical
  let C := WeierstrassCurve.ofJ (0 : k)
  let f := projectionOf C
  have hf : IsCurve k f := isCurve_projectionOf C
  have hs : Smooth f :=
    have := smoothOfRelativeDimension_projectionOf_of_isElliptic C
    SmoothOfRelativeDimension.smooth 1 _
  have : _root_.AlgebraicGeometry.IsProper f := inferInstanceAs (IsProper (projectionOf C))
  have hZ : B.Contains (projOf C) :=
    contains_of_locallyOfFiniteType_of_quasiCompact B S hS
      (Y₀ := AlgebraicSpace.fieldObject hS hk σ) f
  obtain ⟨T, q, e, he⟩ :=
    exists_siteObject_toScheme_map_eq B S hS (Y₀ := AlgebraicSpace.fieldObject hS hk σ) hZ f
  have h : (BigFppfOver.toScheme B S hS).map q ≫ 𝟙 (Spec (.of k)) = e.hom ≫ f :=
    (Category.comp_id _).trans he
  have hT : IsCurve k (e.hom ≫ f) :=
    { toIsIntegral := IsIntegral.of_isIso e.inv
      topologicalKrullDim_eq_one :=
        (e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
          hf.topologicalKrullDim_eq_one }
  exact ⟨T, q, h ▸ hT, h ▸ inferInstance, h ▸ inferInstance⟩

end DCAG.Examples
