/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjBaseChangeTwist/Presentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule
public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra
public import SchemeTheory.ConstructionsOfSchemes.ProjPresentationCompare.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.Descent
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.SectionModule
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.SituationComparison
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.SituationRestrict
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeFunctorial
public import SchemeTheory.Divisors.ConormalAlgebra.GradedPullback
public import SchemeTheory.LimitsOfSchemes.RestrictSections

/-!
# The two constructions of the relative `Proj`

A quasi-coherent graded algebra on a scheme `S` is given as a `SheafGradedAlgebra` or as a
`DCAG.RelativeProj.Situation`, and each has its relative `Proj`. The two schemes over `S` are
isomorphic. On the charts the isomorphism is the one of the graded rings of sections.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist.situation`: the `Situation` given by a
  `SheafGradedAlgebra`.
* `DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist.chartHom`,
  `DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist.chartInv`: the isomorphism of the graded rings
  of sections and its inverse.
* `DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist.presentationIso`: the isomorphism of the
  relative `Proj`s.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist.presentationIso_hom_toBase`: the isomorphism
  is one over `S`.
* `DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist.chart_presentationIso_hom`: the isomorphism on
  the charts.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.RelativeProjBridge DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
open DCAG.AlgebraicGeometry.SheafSymmetricAlgebra
open DCAG.AlgebraicGeometry.RelativeProjDescent DCAG.AlgebraicGeometry.ProjPresentation

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-- The graded algebra of a `SheafGradedAlgebra`, over the structure sheaf of rings. -/
abbrev algebra : SheafOfModules.GradedAlgebra.{u, u} S.ringCatSheaf :=
  situationAlgebra A

/-- This graded algebra is commutative. -/
theorem isCommutative : IsCommutative (algebra A) :=
  fun i j U a b ↦ A.mul_comm i j U.unop a b

/-- Its pieces of negative degree are zero. -/
theorem vanishesInNegativeDegrees : VanishesInNegativeDegrees (algebra A) :=
  fun n hn U x ↦ section_eq_zero_of_isZero (A.negative_isZero n hn) U.unop x

/-- The `Situation` given by a `SheafGradedAlgebra`. -/
abbrev situation : DCAG.RelativeProj.Situation.{u} :=
  situationOfGradedAlgebra (algebra A) (isCommutative A) (vanishesInNegativeDegrees A)
    A.isQuasicoherent

/-- The homogeneous sections of the situation over an open form a graded commutative ring. -/
instance gcommRingSituation (U : S.Opens) :
    DirectSum.GCommRing ((situation A).sectionPieces U) :=
  DCAG.RelativeProj.Situation.sectionRingGradedRing (situation A) U

/-- The ring of sections of the situation over an open is graded. -/
instance gradedRingSituation (U : S.Opens) :
    GradedRing ((situation A).sectionRingGrading U) :=
  DCAG.RelativeProj.Situation.sectionRingGradingGradedRing (situation A) U

/-- The homomorphism of the graded rings of sections over an affine open, from the first
construction to the second. -/
def chartHom (U : S.AffineZariskiSite) :
    (A.toGradedAlgebra).grading U →+*ᵍ (situation A).sectionRingGrading (siteAffineOpen U).1 :=
  situationSectionGradedHom (algebra A) (isCommutative A) (vanishesInNegativeDegrees A)
    A.isQuasicoherent U.toOpens

/-- The inverse of `chartHom`. -/
def chartInv (U : S.AffineZariskiSite) :
    (situation A).sectionRingGrading (siteAffineOpen U).1 →+*ᵍ (A.toGradedAlgebra).grading U :=
  situationSectionGradedInv (algebra A) (isCommutative A) (vanishesInNegativeDegrees A)
    A.isQuasicoherent U.toOpens

/-- The composite `chartInv ∘ chartHom` is the identity. -/
theorem chartInv_comp_chartHom (U : S.AffineZariskiSite) :
    (chartInv A U).comp (chartHom A U) = GradedRingHom.id ((A.toGradedAlgebra).grading U) :=
  situationSectionGradedInv_comp_hom (algebra A) (isCommutative A)
    (vanishesInNegativeDegrees A) A.isQuasicoherent U.toOpens

/-- The composite `chartHom ∘ chartInv` is the identity. -/
theorem chartHom_comp_chartInv (U : S.AffineZariskiSite) :
    (chartHom A U).comp (chartInv A U) =
      GradedRingHom.id ((situation A).sectionRingGrading (siteAffineOpen U).1) :=
  situationSectionGradedHom_comp_inv (algebra A) (isCommutative A)
    (vanishesInNegativeDegrees A) A.isQuasicoherent U.toOpens

/-- The homomorphism `chartHom` is compatible with the maps from the ring of the affine open to the
parts of degree zero. -/
theorem strZero_comp_chartHom (U : S.AffineZariskiSite) :
    (A.toGradedAlgebra).strZero U ≫ CommRingCat.ofHom (chartHom A U).gradedZeroRingHom =
      (DCAG.RelativeProj.Situation.chartData (situation A)).base (siteAffineOpen U) := by
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext ?_)
  refine Eq.trans (congrArg (situationSectionRingEquiv (algebra A) (isCommutative A)
    (vanishesInNegativeDegrees A) A.isQuasicoherent U.toOpens)
    ((A.toGradedAlgebra).coe_strZero_apply U r)) ?_
  refine Eq.trans (situationSectionRingEquiv_strHom (algebra A) (isCommutative A)
    (vanishesInNegativeDegrees A) A.isQuasicoherent U.toOpens r) ?_
  exact (DCAG.AlgebraicGeometry.RelativeProj.projZeroRingHom'_coe_of_mem _
    (DCAG.RelativeProj.Situation.sectionRingBaseMap_mem_zero
      (situation A) U.toOpens r)).symm

/-- The charts of the second relative `Proj` as a family of charts for the first construction. -/
def chartFamily :
    ChartFamily (A.toGradedAlgebra) (DCAG.RelativeProj.Situation.relativeProj (situation A))
      (DCAG.RelativeProj.Situation.relativeProjToBase (situation A)) :=
  ProjPresentation.chartFamily (DCAG.RelativeProj.Situation.chartData (situation A))
    (A.toGradedAlgebra) (chartHom A) (chartInv A) (chartInv_comp_chartHom A)
    (chartHom_comp_chartInv A)
    (fun _ _ h ↦ GradedRingHom.ext fun x ↦
      situationSectionRingEquiv_resRingHom (algebra A) (isCommutative A)
        (vanishesInNegativeDegrees A) A.isQuasicoherent h x)
    (strZero_comp_chartHom A)

/-- The isomorphism of the two relative `Proj`s. -/
def presentationIso :
    (DCAG.AlgebraicGeometry.RelativeProj.relativeProj A).scheme ≅
      DCAG.RelativeProj.Situation.relativeProj (situation A) :=
  (chartFamily A).iso

/-- This isomorphism is compatible with the morphisms to the base. -/
theorem presentationIso_hom_toBase :
    (presentationIso A).hom ≫ DCAG.RelativeProj.Situation.relativeProjToBase (situation A) =
      (DCAG.AlgebraicGeometry.RelativeProj.relativeProj A).toBase :=
  (chartFamily A).iso_hom_comp

/-- The image of the irrelevant ideal under `chartInv` contains the irrelevant ideal. -/
theorem irrelevant_le_map_chartInv (U : S.AffineZariskiSite) :
    HomogeneousIdeal.irrelevant ((A.toGradedAlgebra).grading U) ≤
      (HomogeneousIdeal.irrelevant ((situation A).sectionRingGrading
        (siteAffineOpen U).1)).map (chartInv A U) :=
  DCAG.RelativeProj.irrelevant_le_map_of_comp_eq_id _ _ (chartInv_comp_chartHom A U)

/-- On a chart, the isomorphism is `Proj.map` of `chartInv`. -/
theorem chart_presentationIso_hom (U : S.AffineZariskiSite) :
    (DCAG.AlgebraicGeometry.RelativeProj.relativeProj A).chart U.toOpens
        (isAffineOpen_toOpens U) ≫ (presentationIso A).hom =
      AlgebraicGeometry.Proj.map (chartInv A U) (irrelevant_le_map_chartInv A U) ≫
        DCAG.RelativeProj.Situation.relativeProjChart (situation A) (siteAffineOpen U) :=
  (chartFamily A).chart_iso_hom U

/-- The image of the irrelevant ideal under `chartHom` contains the irrelevant ideal. -/
theorem irrelevant_le_map_chartHom (U : S.AffineZariskiSite) :
    HomogeneousIdeal.irrelevant ((situation A).sectionRingGrading (siteAffineOpen U).1) ≤
      (HomogeneousIdeal.irrelevant ((A.toGradedAlgebra).grading U)).map (chartHom A U) :=
  DCAG.RelativeProj.irrelevant_le_map_of_comp_eq_id _ _ (chartHom_comp_chartInv A U)

/-- On a chart, the inverse of the isomorphism is `Proj.map` of `chartHom`. -/
theorem relativeProjChart_presentationIso_inv (U : S.AffineZariskiSite) :
    DCAG.RelativeProj.Situation.relativeProjChart (situation A) (siteAffineOpen U) ≫
        (presentationIso A).inv =
      AlgebraicGeometry.Proj.map (chartHom A U) (irrelevant_le_map_chartHom A U) ≫
        (DCAG.AlgebraicGeometry.RelativeProj.relativeProj A).chart U.toOpens
          (isAffineOpen_toOpens U) := by
  refine (Iso.comp_inv_eq _).2 ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (fun z ↦ AlgebraicGeometry.Proj.map (chartHom A U)
    (irrelevant_le_map_chartHom A U) ≫ z) (chart_presentationIso_hom A U)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (fun z ↦ z ≫ DCAG.RelativeProj.Situation.relativeProjChart
    (situation A) (siteAffineOpen U)) (AlgebraicGeometry.Proj.map_comp _ _ _ _))
  refine Eq.trans ?_ (congrArg (fun z ↦ z ≫ DCAG.RelativeProj.Situation.relativeProjChart
    (situation A) (siteAffineOpen U))
      (AlgebraicGeometry.Proj.map_congr (chartHom_comp_chartInv A U) _ (by simp))).symm
  refine Eq.trans ?_ (congrArg (fun z ↦ z ≫ DCAG.RelativeProj.Situation.relativeProjChart
    (situation A) (siteAffineOpen U)) AlgebraicGeometry.Proj.map_id).symm
  exact (Category.id_comp _).symm

end DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist

end
