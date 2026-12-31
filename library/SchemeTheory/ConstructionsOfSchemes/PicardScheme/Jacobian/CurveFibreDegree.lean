/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/CurveFibreDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import SchemeTheory.AlgebraicCurves.GenusCurve.SmoothBaseChange
public import SchemeTheory.GroupoidSchemes.AbelianVariety
public import SchemeTheory.MorphismsOfSchemes.Smooth.GeometricallyIrreducible
public import SchemeTheory.PicardSchemesOfCurves.CurveChowZeroDivisor
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.JacobianParametrization
public import SchemeTheory.Varieties.Geometrically.ProperGlobalSections

/-!
# The fibres of a base change of a smooth geometrically irreducible scheme

Let `X` be a smooth and geometrically irreducible scheme over a field `k` and `T` a scheme over `k`.
The fibres of `X_T ⟶ T` are integral.

## Main results

* `DCAG.RigidifiedPicard.isPullback_fiber_bcProj`: the fibre over `t` is the base change of `X` to
  the residue field of `t`.
* `DCAG.RigidifiedPicard.isIntegral_curveFibre`: it is integral.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.RigidifiedPicard

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The fibre of `X_T ⟶ T` over `t` is the fibre product of `X` and the spectrum of the residue
field of `t` over `Spec k`. -/
theorem isPullback_fiber_bcProj (T : Over (Spec (.of k))) (t : T.left) :
    IsPullback ((pullback.snd f T.hom).fiberι t ≫ pullback.fst f T.hom)
      ((pullback.snd f T.hom).fiberToSpecResidueField t) f
      (T.left.fromSpecResidueField t ≫ T.hom) :=
  IsPullback.paste_horiz (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback f T.hom)

/-- Let `X` be smooth and geometrically irreducible over `k`. The fibres of `X_T ⟶ T` are
integral. -/
theorem isIntegral_curveFibre [Smooth f] [GeometricallyIrreducible f] (T : Over (Spec (.of k)))
    (t : T.left) : IsIntegral ((pullback.snd f T.hom).fiber t) := by
  have := geometricallyIntegral_of_smooth f
  exact GeometricallyIntegral.geometrically_isIntegral (f := f) _ _ _
    (isPullback_fiber_bcProj f T t)

end DCAG.RigidifiedPicard
