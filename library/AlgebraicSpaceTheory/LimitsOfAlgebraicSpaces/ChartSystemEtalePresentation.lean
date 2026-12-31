/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ChartSystemEtalePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedRelationSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.StagesReindex
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDirectImageChartEqualizer
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.NoetherianSystem

/-!
# Affine étale charts of the stages of a limit

A quasi-compact algebraic space has an étale surjective chart by an affine scheme.  If `U₀` is an
étale chart of a stage `X₀` of a limit of algebraic spaces, then the base change of `U₀` to `X_j` is
an étale chart of `X_j`.

## Main definitions

* `AlgebraicGeometry.Space.LimitSituation.stagesEtaleChart`: the chart of a stage, as an object of
  its small étale site.

## Main results

* `AlgebraicGeometry.Space.exists_affine_isSurjective_etaleChart`
* `AlgebraicGeometry.Space.AffineChartSystem.isEtaleChart_stageMap`

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-- A quasi-compact algebraic space has an étale surjective chart by an affine scheme. -/
theorem exists_affine_isSurjective_etaleChart (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (hqc : IsQuasiCompactSpace B S hS F) :
    ∃ (U : BigAffineFppf B S hS)
      (f : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U) ⟶ F),
      IsEtaleChart B S hS F (CostructuredArrow.mk f) ∧ IsSurjective B S hS f := by
  obtain ⟨U, f, haff, hsurj, hetale⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS F hF).1 hqc
  exact ⟨⟨U, haff⟩, f, presheaf_etale_of_isEtale B S hS hetale,
    (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U f).1 hsurj⟩

section Chart

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Category.{u} I] {i₀ : I}
  {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U₀ : BigAffineFppf B S hS}
  {f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj i₀}

namespace AffineChartSystem

variable (C : AffineChartSystem B S hS i₀ D U₀ f₀)

/-- If the chart `U₀ ⟶ D i₀` is étale, so is its base change `U_j ⟶ D j`. -/
theorem isEtaleChart_stageMap
    (hf₀ : IsEtaleChart B S hS (D.obj i₀) (CostructuredArrow.mk f₀)) (j : Over i₀) :
    IsEtaleChart B S hS (D.obj j.left) (CostructuredArrow.mk (C.stageMap j)) :=
  (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback (C.isPullback j).flip hf₀

end AffineChartSystem

end Chart

namespace LimitSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  (A : LimitSituation B S hS X) {U₀ : BigAffineFppf B S hS}
  {f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ A.system.obj (op A.base)}
  (C : AffineChartSystem B S hS (op A.base) A.system U₀ f₀)
  (hf₀ : IsEtaleChart B S hS (A.system.obj (op A.base)) (CostructuredArrow.mk f₀))

/-- The base change of an étale chart `U₀` of the chosen stage to the stage `i`, as an object of the
small étale site of the stage `i`. -/
noncomputable def stagesEtaleChart (i : A.Stages) : SmallEtale B S hS (A.stage i.1).obj :=
  ⟨CostructuredArrow.mk (C.stageMap ((stagesOverEquivalence A).functor.obj (op i))),
    C.isEtaleChart_stageMap hf₀ _⟩

end LimitSituation

end AlgebraicGeometry.Space

end
