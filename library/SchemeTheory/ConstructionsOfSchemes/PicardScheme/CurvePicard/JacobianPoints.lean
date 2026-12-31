/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/JacobianPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.GroupoidSchemes.PicardScheme.CurvePicard.Jacobian
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicard.FieldPoints
import SchemeTheory.EtaleCohomology.CohomologyOfAPoint

/-!
# Points of degree `0` of the Picard functor of a curve over a field

Let `X` be a smooth projective curve over a field `k` with a rational point and `K` an extension
field of `k`. The points of degree `0` of the Picard functor of `X` on `Spec K` are the elements of
degree `0` of the Picard group of `X_K`.

## Main definitions

* `DCAG.PicardFunctor.picardFieldAddEquiv`: the isomorphism of the points on `Spec K` with the
  Picard group of `X_K`.
* `DCAG.PicardFunctor.degreeZeroFieldAddEquiv`: its restriction to the elements of degree `0`.

## Main results

* `DCAG.PicardFunctor.curveFibreDegree_fieldObj`: the isomorphism preserves the degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.PicardFunctor

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
  [(picardFunctor B hX hk f).IsRepresentable]
  (K : Type u) [Field K] [Algebra k K] (hK : B.Contains (Spec (.of K)))

/-- The Picard group of `Spec K` is trivial. -/
instance subsingleton_picardAt_fieldObj :
    Subsingleton (DCAG.Picard.ofScheme
      ((BigFppfOver.toScheme B (Spec (.of k)) hk).obj (fieldObj B hk K hK))) :=
  AlgebraicGeometry.subsingleton_picardGroup_spec_field K

/-- The group of points of the Picard functor of `X` on `Spec K` is isomorphic to the Picard group
of `X_K`. -/
def picardFieldAddEquiv :
    (picardFunctor B hX hk f).obj (op (fieldObj B hk K hK)) ≃+
      schemePicard (baseChange B hX hk f (fieldObj B hk K hK)) :=
  (picardAddEquivOfSubsingleton B hX hk f σ hσ
    (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) (fieldObj B hk K hK)).symm.trans
    (DCAG.GluePicard.picardModelAddEquiv
      (baseChange B hX hk f (fieldObj B hk K hK)).toRingedSpace)

omit [(picardFunctor B hX hk f).IsRepresentable] in
/-- The degree on the fibre of a point of the Picard functor on `Spec K` is the degree of the
corresponding element of the Picard group of `X_K`. -/
theorem curveFibreDegree_fieldObj (ξ : (picardFunctor B hX hk f).obj (op (fieldObj B hk K hK)))
    (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj (fieldObj B hk K hK)) :
    curveFibreDegree B hX hk f σ hσ (fieldObj B hk K hK) ξ t =
      picardDegree K (fieldCurve B hX hk f K hK) (topologicalKrullDim_fieldCurve_le B hX hk f K hK)
        (picardFieldAddEquiv B hX hk f σ hσ K hK ξ) := by
  obtain ⟨x, rfl⟩ := (bijective_toPicardFunctorHom_of_subsingleton B hX hk f σ hσ
    (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) (fieldObj B hk K hK)).2 ξ
  have hx : (picardAddEquivOfSubsingleton B hX hk f σ hσ
      (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) (fieldObj B hk K hK)).symm
        (toPicardFunctorHom B hX hk f (fieldObj B hk K hK) x) = x :=
    (picardAddEquivOfSubsingleton B hX hk f σ hσ _ (fieldObj B hk K hK)).symm_apply_apply x
  simp only [picardFieldAddEquiv, AddEquiv.trans_apply, hx]
  exact fibreDegree_fieldObj B hX hk f σ hσ _ K hK x t

/-- The points of degree `0` of the Picard functor on `Spec K` are the elements of degree `0` of the
Picard group of `X_K`. -/
def degreeZeroFieldAddEquiv :
    degreeZeroAddSubgroup B hX hk f σ hσ (fieldObj B hk K hK) ≃+
      picardDegreeZero K (fieldCurve B hX hk f K hK)
        (topologicalKrullDim_fieldCurve_le B hX hk f K hK) where
  toFun ξ := ⟨picardFieldAddEquiv B hX hk f σ hσ K hK ξ.1, by
    have hne : Nonempty ((BigFppfOver.toScheme B (Spec (.of k)) hk).obj (fieldObj B hk K hK)) :=
      inferInstanceAs (Nonempty (Spec (.of K)))
    exact (curveFibreDegree_fieldObj B hX hk f σ hσ K hK ξ.1 hne.some).symm.trans
      (ξ.2 hne.some)⟩
  invFun y := ⟨(picardFieldAddEquiv B hX hk f σ hσ K hK).symm y.1, fun t ↦ by
    change curveFibreDegree B hX hk f σ hσ (fieldObj B hk K hK)
      ((picardFieldAddEquiv B hX hk f σ hσ K hK).symm y.1) t = 0
    rw [curveFibreDegree_fieldObj, AddEquiv.apply_symm_apply]
    exact y.2⟩
  left_inv ξ := Subtype.ext (AddEquiv.symm_apply_apply _ _)
  right_inv y := Subtype.ext (AddEquiv.apply_symm_apply _ _)
  map_add' ξ η := Subtype.ext (map_add (picardFieldAddEquiv B hX hk f σ hσ K hK) ξ.1 η.1)

end DCAG.PicardFunctor

end
