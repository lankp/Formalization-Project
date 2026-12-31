/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/CurveBridges.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.PicardScheme.Jacobian.PicardSpecField
public import SchemeTheory.MorphismsOfSchemes.Smooth.GeometricallyIrreducible
public import SchemeTheory.PicardSchemesOfCurves.CurveChowZeroDivisor
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardZeroRepresentable
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.RigidifiedPicardDegree
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.PicardSchemeCurve.PointedCurveStructureSheaf
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Representability.TranslatedCharts
public import SchemeTheory.Varieties.Curve.Defs
import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
import SchemeTheory.AlgebraicCurves.GenusCurve.SmoothBaseChange
import SchemeTheory.AlgebraicCurves.GenusCurve.SmoothConnected
import SchemeTheory.GroupoidSchemes.AbelianVariety
import SchemeTheory.GroupoidSchemes.OverField.AbelianVariety
import SchemeTheory.Varieties.PicardScheme.Jacobian.RepresentedPicardZero

/-!
# Curves over a field as relative curves

Let $X$ be a proper scheme over a field $k$ with a rational point. The properties of the morphism
$X \to \operatorname{Spec} k$ that the study of its Picard functor needs are those of $X$.

## Main results

* `DCAG.RigidifiedPicard.isIso_bcProj_c`: the direct image of the structure sheaf of $X_T$ is
  $\mathcal{O}_T$ for every scheme $T$ over $k$.
* `DCAG.RigidifiedPicard.isCurve_of_smoothOfRelativeDimension_one`: a proper geometrically
  irreducible scheme that is smooth of relative dimension one is a curve.
* `DCAG.RigidifiedPicard.topologicalKrullDim_fiber_spec`: the dimension of the fibre is that of $X$.
* `DCAG.RigidifiedPicard.exists_degree_eq`: a curve with a rational point has classes of every
  degree.

## References

* [Stacks Project, Tag 0B9U](https://stacks.math.columbia.edu/tag/0B9U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.RigidifiedPicard

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Let $X$ be an integral and universally closed scheme over $k$ with a rational point. Then
$\mathcal{O}_T \to \pi_*\mathcal{O}_{X_T}$ is an isomorphism for every scheme $T$ over $k$, where
$\pi : X_T \to T$ is the projection. -/
theorem isIso_bcProj_c [IsIntegral X] [UniversallyClosed f] [QuasiSeparated f]
    (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) (T : Over (Spec (.of k))) :
    IsIso (bcProj f T).toLRSHom.toHom.c :=
  isIso_c_baseChange_of_section_of_universallyClosed f σ hσ T.hom

/-- The fibre of $X \to \operatorname{Spec} k$ has the dimension of $X$. -/
theorem topologicalKrullDim_fiber_spec [LocallyOfFiniteType f] (s : Spec (.of k)) :
    topologicalKrullDim ↥(f.fiber s) = topologicalKrullDim X := by
  let := residueFieldAlgebra (𝟙 (Spec (.of k))) s
  exact topologicalKrullDim_baseChange k ((Spec (.of k)).residueField s) _ _ f
    (isPullback_fiber f (IsPullback.id_horiz f) s)

/-- A smooth geometrically irreducible scheme over a field is integral. -/
theorem isIntegral_of_smooth_geometricallyIrreducible [Smooth f] [GeometricallyIrreducible f] :
    IsIntegral X :=
  have := geometricallyIntegral_of_smooth f
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  GeometricallyIntegral.isIntegral_of_subsingleton f

/-- A proper geometrically irreducible scheme over a field that is smooth of relative dimension one
is a curve. -/
theorem isCurve_of_smoothOfRelativeDimension_one [IsProper f] [GeometricallyIrreducible f]
    [SmoothOfRelativeDimension 1 f] : IsCurve k f :=
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  isCurve_of_finrank_eq_one f (DCAG.WeilCohomology.curveHasOneDimensionalSections k f)

/-- A smooth proper geometrically irreducible curve with a rational point has a Picard class of
degree $g$ for every natural number $g$: the class of $g$ times the point. -/
theorem exists_degree_eq [IsProper f] [Smooth f] [GeometricallyIrreducible f]
    [SmoothOfRelativeDimension 1 f]
    (hdim : ∀ s : Spec (.of k), topologicalKrullDim ↥(f.fiber s) ≤ 1)
    (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) (g : ℕ) :
    ∃ θ : DCAG.Picard.ofScheme X, ∀ s, relativeInvertibleDegreeHomAt f hdim s θ = g := by
  have hdimX := (isCurve_of_smoothOfRelativeDimension_one f).topologicalKrullDim_eq_one.le
  have h0 := DCAG.WeilCohomology.curveHasOneDimensionalSections k f
  have := isEffectiveCartierDivisor_of_section f h0 σ hσ
  refine ⟨g • DCAG.Divisors.picardClass (Scheme.IdealSheafData.vanishingIdeal
    (⟨{σ (IsLocalRing.closedPoint k)}, isClosed_singleton_of_section f σ hσ⟩ :
      TopologicalSpace.Closeds X)),
    fun s ↦ ?_⟩
  rw [relativeInvertibleDegreeHomAt_eq_invertibleCurveDegreeHom f hdim hdimX s, map_nsmul,
    invertibleCurveDegreeHom_divisorPicardClass_point k f hdimX h0 σ hσ, nsmul_eq_mul, mul_one]

end DCAG.RigidifiedPicard

end
