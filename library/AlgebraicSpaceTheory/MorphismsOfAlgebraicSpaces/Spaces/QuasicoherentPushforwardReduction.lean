/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentPushforwardReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePushforwardChartRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# The base change of a morphism along an étale chart

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `V` an étale chart of `Y`.

## Main definitions

* `AlgebraicGeometry.Space.chartBaseChangeProjection`: the base change `V ×_Y X ⟶ V` of `f`.

## Main results

* `AlgebraicGeometry.Space.isPullback_chartBaseChangeProjection`: the square is cartesian.
* `AlgebraicGeometry.Space.isQuasiCompact_chartBaseChangeProjection`,
  `AlgebraicGeometry.Space.isQuasiSeparated_chartBaseChangeProjection`: the base change of a
  quasi-compact or quasi-separated morphism.
* `AlgebraicGeometry.Space.isQuasiCompactSpace_chartBaseChange`,
  `AlgebraicGeometry.Space.exists_affine_etale_surjective_chart_chartBaseChange`: if `f` is
  quasi-compact and `V` is affine, then `V ×_Y X` is quasi-compact and has an affine surjective
  étale chart.

## References

* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
* [Stacks Project, Tag 03HF](https://stacks.math.columbia.edu/tag/03HF)
* [Stacks Project, Tag 03KL](https://stacks.math.columbia.edu/tag/03KL)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : AlgebraicSpaces B S hS}

/-- The base change `V ×_Y X ⟶ V` of `f : X ⟶ Y` along an étale chart `V` of `Y`. -/
noncomputable abbrev chartBaseChangeProjection (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    (SpacesEtale.toSpaces B S hS X).obj (chartBaseChange B S hS f V) ⟶
      (SpacesEtale.toSpaces B S hS Y).obj ((comparisonFunctor B S hS Y).obj V) :=
  (spacesBaseChange B S hS f).projection.app ((comparisonFunctor B S hS Y).obj V)

/-- The base change along an étale chart is a cartesian square of presheaves. -/
theorem isPullback_chartBaseChangeProjection (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    IsPullback (chartBaseChangeProjection B S hS f V).hom
      (chartBaseChange B S hS f V).1.hom.hom
      ((comparisonFunctor B S hS Y).obj V).1.hom.hom f.hom :=
  AlgebraicSpaces.isPullback_hom _ _ _ ((spacesBaseChange B S hS f).isPullback
    ((comparisonFunctor B S hS Y).obj V))

/-- **Stacks 03HF**, along an étale chart. If `f` is quasi-compact, so is `V ×_Y X ⟶ V`. -/
theorem isQuasiCompact_chartBaseChangeProjection (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (hfqc : IsQuasiCompact B S hS f.hom) :
    IsQuasiCompact B S hS (chartBaseChangeProjection B S hS f V).hom :=
  isQuasiCompact_of_isPullback B S hS
    (isPullback_chartBaseChangeProjection B S hS f V).flip hfqc

/-- **Stacks 03KL, (3)**, along an étale chart. If `f` is quasi-separated, so is `V ×_Y X ⟶ V`. -/
theorem isQuasiSeparated_chartBaseChangeProjection (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (hfqs : IsQuasiSeparated B S hS f.hom) :
    IsQuasiSeparated B S hS (chartBaseChangeProjection B S hS f V).hom :=
  isQuasiSeparated_of_isPullback B S hS
    (isPullback_chartBaseChangeProjection B S hS f V).flip hfqs

/-- An affine étale chart is a quasi-compact algebraic space. -/
theorem isQuasiCompactSpace_chart (V : SmallEtale B S hS Y.1)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V))) :
    IsQuasiCompactSpace B S hS (yoneda.obj ((SmallEtale.toOver B S hS Y.1).obj V)) :=
  IsAffineSpace.isQuasiCompactSpace ⟨_, hV, ⟨Iso.refl _⟩⟩

/-- If `f` is quasi-compact and the étale chart `V` is affine, then `V ×_Y X` is quasi-compact. -/
theorem isQuasiCompactSpace_chartBaseChange (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V)))
    (hfqc : IsQuasiCompact B S hS f.hom) :
    IsQuasiCompactSpace B S hS
      ((SpacesEtale.toSpaces B S hS X).obj (chartBaseChange B S hS f V)).1 :=
  IsQuasiCompactSpace.of_iso B S hS
    (hfqc _ (isAlgebraicSpace_yoneda B S hS _) (isQuasiCompactSpace_chart B S hS V hV)
      ((comparisonFunctor B S hS Y).obj V).1.hom.hom)
    (IsPullback.isoPullback (h := isPullback_chartBaseChangeProjection B S hS f V)).symm

/-- **Stacks 03H6**, for a base change. If `f` is quasi-compact and the étale chart `V` is affine,
then `V ×_Y X` has an affine surjective étale chart. -/
theorem exists_affine_etale_surjective_chart_chartBaseChange (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V)))
    (hfqc : IsQuasiCompact B S hS f.hom) :
    ∃ (W : BigFppfOver B S hS)
      (p : yoneda.obj W ⟶
        ((SpacesEtale.toSpaces B S hS X).obj (chartBaseChange B S hS f V)).1),
      IsAffine ((BigFppfOver.toScheme B S hS).obj W) ∧
        (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf p ∧
        IsEtale B S hS p :=
  (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS _
    ((SpacesEtale.toSpaces B S hS X).obj (chartBaseChange B S hS f V)).2).1
    (isQuasiCompactSpace_chartBaseChange B S hS f V hV hfqc)

end AlgebraicGeometry.Space

end
