/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.BaseChangeDegree
import
    StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineCharacterization
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.JacobianDimension
import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilyFibres
import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilySmooth

/-!
# Abelian varieties of dimension one exist

Over every algebraically closed field there is an abelian variety of dimension one: the Jacobian of
a smooth plane cubic. So the hypotheses of [Lan26k, Example 5.3] are satisfiable.

## Main results

* `FourierMukai.Examples.isCurve_projectionOf`: a plane cubic with invertible discriminant over a
  field is a curve.
* `FourierMukai.Examples.exists_isAbelianVariety_topologicalKrullDim_eq_one`: the existence.

## References

* [Lan26k] Example 5.3.

## Tags

elliptic curve, Jacobian, abelian variety
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ModuliEllipticCurves

namespace FourierMukai.Examples

universe u

variable {k : Type u} [Field k]

/-- A plane cubic in Weierstrass form with invertible discriminant over a field is a curve. -/
theorem isCurve_projectionOf (W : WeierstrassCurve k) (hW : IsUnit W.Δ) :
    IsCurve k (Weierstrass.projectionOf W) := by
  let π := Weierstrass.projectionOf W
  have : IsProper π := Weierstrass.isProper_projectionOf _
  have : SmoothOfRelativeDimension 1 π := Weierstrass.smoothOfRelativeDimension_projectionOf W hW
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  have hfin : letI : Algebra k Γ(Weierstrass.projOf W, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom.toAlgebra
      Module.finrank k Γ(Weierstrass.projOf W, ⊤) = 1 :=
    (finrank_structureSheafCohomology_zero_eq_finrank_globalSections k π).symm.trans
      (Weierstrass.finrank_structureSheafCohomology_projectionOf_zero W)
  have : GeometricallyIntegral π :=
    ((isIso_globalSections_tfae_geometricallyConnected_irreducible_integral k π
      (isGeometricallyNormal_of_smooth π)).out 1 4).1
        (isIso_globalSections_of_finrank_eq_one π hfin)
  have : IsIntegral (Weierstrass.projOf W) := GeometricallyIntegral.isIntegral_of_subsingleton π
  have : IsProperVariety k π := { }
  exact (isCurve_iff k π).2
    ⟨inferInstance, by exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension π 1⟩

/-- **Over every algebraically closed field there is an abelian variety of dimension one**: the
Jacobian of a smooth plane cubic, whose dimension is the genus of the cubic (AxiomMath's
`exists_jacobian_data_abelianVarietyDimension_eq_genus` and `Weierstrass.genus_projectionOf`). -/
theorem exists_isAbelianVariety_topologicalKrullDim_eq_one [IsAlgClosed k] :
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A),
      AlgebraicGeometry.IsAbelianVariety k A ∧ topologicalKrullDim A.left = 1 := by
  classical
  let W := WeierstrassCurve.ofJ (0 : k)
  have : IsProper (Weierstrass.projectionOf W) := Weierstrass.isProper_projectionOf _
  have := isCurve_projectionOf W W.isUnit_Δ
  have : SmoothOfRelativeDimension 1 (Weierstrass.projectionOf W) :=
    Weierstrass.smoothOfRelativeDimension_projectionOf W W.isUnit_Δ
  have : Smooth (Weierstrass.projectionOf W) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨A, hA, hA', -, hd⟩ := Stacks.Zeta.exists_jacobian_data_abelianVarietyDimension_eq_genus
    (Weierstrass.projectionOf W)
    (IsCurve.topologicalKrullDim_eq_one (f := Weierstrass.projectionOf W)).le
  refine ⟨A, hA, hA', ?_⟩
  rw [Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension A, hd,
    Weierstrass.genus_projectionOf]
  rfl

end FourierMukai.Examples
