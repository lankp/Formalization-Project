/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupEquivalenceRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.DescentEquivalenceRelation
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupRelativeProj

/-!
# When the glueing relation of a blowup is an equivalence relation

Let `(U, R)` be an étale presentation of an algebraic space and `P_R ⇉ P_U` the relation of the
blowups of `R` and `U` in the inverse images of a closed subspace. This file reduces the statement
that it is an equivalence relation to three equations.

## Main definitions

* `AlgebraicGeometry.Space.presentationEquivalenceRelation` is the equivalence relation `R ⇉ U` with
  its witnesses.

## Main results

* `AlgebraicGeometry.Space.isPullback_post_reesProjTarget` and
  `AlgebraicGeometry.Space.isPullback_post_reesProjSource`: `P_R` is the base change of `P_U` in the
  category of `S`-schemes.
* `AlgebraicGeometry.Space.isEquivalenceRelation_post_reesProj_of_normalisation`: the reduction to
  three equations.

## References

* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
* [Stacks Project, Tag 084C](https://stacks.math.columbia.edu/tag/084C)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}

/-! ### The relation of a presentation -/

/-- The two maps `R ⇉ U` of an étale presentation form an equivalence relation. -/
theorem isEquivalenceRelation_presentationRelation
    (P : Presentation B S hS X.obj X.property) :
    CategoryTheory.IsEquivalenceRelation ((Over.post B.inclusion).map P.target)
      ((Over.post B.inclusion).map P.source) := by
  have h := P.isEtaleEquivalenceRelation.isEquivalenceRelation
  have et : DCAG.Groupoids.PreRelation.target
      (Limits.prod.lift ((Over.post B.inclusion).map P.target)
        ((Over.post B.inclusion).map P.source)) =
      (Over.post B.inclusion).map P.target := Limits.prod.lift_fst _ _
  have es : DCAG.Groupoids.PreRelation.source
      (Limits.prod.lift ((Over.post B.inclusion).map P.target)
        ((Over.post B.inclusion).map P.source)) =
      (Over.post B.inclusion).map P.source := Limits.prod.lift_snd _ _
  rw [et, es] at h
  exact h

/-- The equivalence relation `R ⇉ U` of an étale presentation, with chosen witnesses of reflexivity,
symmetry and transitivity. -/
def presentationEquivalenceRelation (P : Presentation B S hS X.obj X.property) :
    EquivalenceRelation ((Over.post B.inclusion).map P.target)
      ((Over.post B.inclusion).map P.source) :=
  (isEquivalenceRelation_presentationRelation P).nonempty_equivalenceRelation.some

/-! ### The two cartesian squares -/

variable (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
  (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
  (P : Presentation B S hS X.obj X.property)
  (hcU : B.Contains (reesChartSituation N hN P).relativeProj)
  (hcR : B.Contains (reesRelationSituation N hN P).relativeProj)

/-- In the category of `S`-schemes, `P_R` is the base change of `P_U` along the target map. -/
theorem isPullback_post_reesProjTarget :
    IsPullback ((Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR))
      ((Over.post B.inclusion).map (reesProjRelationHom N hN P hcR))
      ((Over.post B.inclusion).map (reesProjChartHom N hN P hcU))
      ((Over.post B.inclusion).map P.target) :=
  RelativeProjGlueingData.isPullback_post (isPullback_reesProjTarget N hN P hcU hcR)

/-- In the category of `S`-schemes, `P_R` is the base change of `P_U` along the source map. -/
theorem isPullback_post_reesProjSource :
    IsPullback ((Over.post B.inclusion).map (reesProjSource N hN P hcU hcR))
      ((Over.post B.inclusion).map (reesProjRelationHom N hN P hcR))
      ((Over.post B.inclusion).map (reesProjChartHom N hN P hcU))
      ((Over.post B.inclusion).map P.source) :=
  RelativeProjGlueingData.isPullback_post (isPullback_reesProjSource N hN P hcU hcR)

/-! ### The three equations -/

/-- The fibre product `P_R ×_{P_U} P_R` of the source and the target projection. -/
abbrev reesProjTransitivityCone :
    PullbackCone ((Over.post B.inclusion).map (reesProjSource N hN P hcU hcR))
      ((Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR)) :=
  PullbackCone.mk (pullback.fst _ _) (pullback.snd _ _) pullback.condition

/-- The projections `P_R ⇉ P_U` form an equivalence relation if the lifts to `P_R` of the
reflexivity, symmetry and transitivity witnesses of `R ⇉ U`, which are compatible with the target
projection, are compatible with the source projection. -/
theorem isEquivalenceRelation_post_reesProj_of_normalisation
    (e : EquivalenceRelation ((Over.post B.inclusion).map P.target)
      ((Over.post B.inclusion).map P.source))
    (hr : DCAG.Descent.reflHom e.toReflexiveRelation
          (isPullback_post_reesProjTarget N hN P hcU hcR) ≫
        (Over.post B.inclusion).map (reesProjSource N hN P hcU hcR) = 𝟙 _)
    (hs : DCAG.Descent.symHom e.toSymmetricRelation
          (isPullback_post_reesProjTarget N hN P hcU hcR)
          (isPullback_post_reesProjSource N hN P hcU hcR) ≫
        (Over.post B.inclusion).map (reesProjSource N hN P hcU hcR) =
      (Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR))
    (ht : DCAG.Descent.transHom e.toTransitiveRelation
          (isPullback_post_reesProjTarget N hN P hcU hcR)
          (isPullback_post_reesProjSource N hN P hcU hcR)
          (reesProjTransitivityCone N hN P hcU hcR) ≫
        (Over.post B.inclusion).map (reesProjSource N hN P hcU hcR) =
      (reesProjTransitivityCone N hN P hcU hcR).snd ≫
        (Over.post B.inclusion).map (reesProjSource N hN P hcU hcR)) :
    CategoryTheory.IsEquivalenceRelation
      ((Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR))
      ((Over.post B.inclusion).map (reesProjSource N hN P hcU hcR)) :=
  DCAG.Descent.isEquivalenceRelation_of_canonical e
    (isPullback_post_reesProjTarget N hN P hcU hcR)
    (isPullback_post_reesProjSource N hN P hcU hcR)
    (reesProjTransitivityCone N hN P hcU hcR) (pullbackIsPullback _ _) hr hs ht

end AlgebraicGeometry.Space

end
