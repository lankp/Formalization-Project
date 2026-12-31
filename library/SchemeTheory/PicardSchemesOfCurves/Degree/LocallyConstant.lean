/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/RelativeCurveDegreeLocallyConstant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, texts, proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.Degree.Relative
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.FibreEulerCharacteristicLocallyConstant
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatRankOpenUniversal
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.CohomologyOpenSubfunctor

/-!
# The degree on the fibres of a flat proper relative curve is locally constant

The degree of an invertible module on a fibre is the difference of its Euler characteristic and that
of the structure sheaf. For a flat, proper and finitely presented morphism both are locally constant
on the base.

## Main results

* `AlgebraicGeometry.isLocallyConstant_relativeInvertibleDegreeHom`: the degree function of a class
  of $\operatorname{Pic}(Y)$ is locally constant on $T$, for $Y \to T$ flat, proper and of finite
  presentation with fibres of dimension at most one.

## References

* [Stacks Project, Tag 0B9T](https://stacks.math.columbia.edu/tag/0B9T)
* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

universe u

namespace AlgebraicGeometry

variable {Y T : Scheme.{u}} (π : Y ⟶ T) [IsProper π]
  (hdim : ∀ t : T, topologicalKrullDim ↥(π.fiber t) ≤ 1)

/-- The degree on the fibre over `t` is the difference of the Euler characteristics of the module
and of the structure sheaf on the fibre. -/
private theorem relativeInvertibleDegreeHom_eq_fibreEulerCharacteristic_sub
    (c : DCAG.Picard.ofScheme Y) :
    relativeInvertibleDegreeHom π hdim c =
      fibreEulerCharacteristic π (DCAG.Picard.picardRepresentative Y.toRingedSpace c).obj -
        fibreEulerCharacteristic π (SheafOfModules.unit Y.ringCatSheaf) := by
  funext t
  obtain ⟨e⟩ := DCAG.RigidifiedPicard.nonempty_iso_pullback_picardRepresentative (π.fiberι t) c
  have h : relativeInvertibleDegreeHom π hdim c t =
      eulerSum (T.residueField t) (π.fiberToSpecResidueField t)
          (DCAG.Picard.picardRepresentative (π.fiber t).toRingedSpace
            (DCAG.Picard.schemePullbackClass (π.fiberι t) c)).obj -
        eulerSum (T.residueField t) (π.fiberToSpecResidueField t)
          (SheafOfModules.unit (π.fiber t).ringCatSheaf) := rfl
  exact h.trans (congrArg₂ _ (eulerSum_congr _ _ e).symm
    (eulerSum_congr _ _ (Scheme.Modules.pullbackUnitIso (π.fiberι t))).symm)

/-- **The degree of a class on the fibres of a flat proper relative curve is locally constant on
the base.** -/
theorem isLocallyConstant_relativeInvertibleDegreeHom [Flat π] (hfp : FinitePresentation π)
    (c : DCAG.Picard.ofScheme Y) : IsLocallyConstant (relativeInvertibleDegreeHom π hdim c) := by
  obtain ⟨hLfp, hLflat⟩ := isFinitePresentation_and_isFlatOver_of_isInvertible π _
    (DCAG.Picard.picardRepresentative Y.toRingedSpace c).property
  obtain ⟨hOfp, hOflat⟩ := isFinitePresentation_and_isFlatOver_of_isInvertible π
    (SheafOfModules.unit Y.ringCatSheaf) (DCAG.SheafOfModules.isInvertible_unit _ _)
  rw [relativeInvertibleDegreeHom_eq_fibreEulerCharacteristic_sub]
  exact (isLocallyConstant_fibreEulerCharacteristic π hfp _ hLfp hLflat).sub
    (isLocallyConstant_fibreEulerCharacteristic π hfp _ hOfp hOflat)

end AlgebraicGeometry

end
