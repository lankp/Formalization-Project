/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesProjChartBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.ReesProjBridge

/-!
# The blowup and the relative `Proj` of the Rees algebra on charts

The isomorphism from the relative `Proj` of the Rees algebra `DCAG.Blowup.reesSheafGradedAlgebra` to
the blowup. Over an affine open it is `Proj` of an isomorphism of graded rings.

## Main definitions

* `DCAG.Blowup.reesChartGradedHom`: the isomorphism of the graded rings of sections over an affine
  open.
* `DCAG.Blowup.reesProjBlowUpIso`: the isomorphism of the schemes.

## Main results

* `DCAG.Blowup.chart_reesProjBlowUpIso_hom`: the isomorphism on the charts.

## References

* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjDescent
open DCAG.AlgebraicGeometry.ProjPresentation

universe u

namespace DCAG.Blowup

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-! ### The graded comparison of the two spellings of the Rees algebra's sections -/

/-- The homomorphism from the graded ring of sections of `reesSheafGradedAlgebra` to that of
`AlgebraicGeometry.reesSituation`. -/
def reesChartGradedHom (U : X.AffineZariskiSite) :
    ((reesSheafGradedAlgebra I).toGradedAlgebra).grading U →+*ᵍ
      (AlgebraicGeometry.reesSituation I).sectionRingGrading (siteAffineOpen U).1 :=
  ((reesSituationModel I).sectionGradedHom (siteAffineOpen U)).comp (reesChartHom I U)

/-- The inverse of `reesChartGradedHom`. -/
def reesChartGradedInv (U : X.AffineZariskiSite) :
    (AlgebraicGeometry.reesSituation I).sectionRingGrading (siteAffineOpen U).1 →+*ᵍ
      ((reesSheafGradedAlgebra I).toGradedAlgebra).grading U :=
  (reesChartInv I U).comp ((reesSituationModel I).sectionGradedHomInv (siteAffineOpen U))

/-- `reesChartInv` is a left inverse of `reesChartHom`. -/
theorem reesChartInv_comp_hom (U : X.AffineZariskiSite) :
    (reesChartInv I U).comp (reesChartHom I U) =
      GradedRingHom.id (((reesSheafGradedAlgebra I).toGradedAlgebra).grading U) :=
  situationSectionGradedInv_comp_hom (reesGradedAlgebra I) (reesIsCommutative I)
    (reesVanishesInNegativeDegrees I) (reesIsQuasicoherent I) U.toOpens

/-- `reesChartInv` is a right inverse of `reesChartHom`. -/
theorem reesChartHom_comp_inv (U : X.AffineZariskiSite) :
    (reesChartHom I U).comp (reesChartInv I U) =
      GradedRingHom.id ((reesSituation I).sectionRingGrading (siteAffineOpen U).1) :=
  situationSectionGradedHom_comp_inv (reesGradedAlgebra I) (reesIsCommutative I)
    (reesVanishesInNegativeDegrees I) (reesIsQuasicoherent I) U.toOpens

/-- `reesChartGradedInv` is a left inverse of `reesChartGradedHom`, on elements. -/
theorem reesChartGradedInv_hom_apply (U : X.AffineZariskiSite)
    (x : ((reesSheafGradedAlgebra I).toGradedAlgebra).ring U) :
    reesChartGradedInv I U (reesChartGradedHom I U x) = x := by
  have h := GradedRingHom.congr_fun (reesChartInv_comp_hom I U) x
  rw [GradedRingHom.comp_apply, GradedRingHom.id_apply] at h
  refine Eq.trans ?_ h
  exact congrArg (reesChartInv I U)
    ((reesSituationModel I).sectionInv_sectionHom (siteAffineOpen U) (reesChartHom I U x))

/-- `reesChartGradedInv` is a right inverse of `reesChartGradedHom`, on elements. -/
theorem reesChartGradedHom_inv_apply (U : X.AffineZariskiSite)
    (y : (AlgebraicGeometry.reesSituation I).sectionRing (siteAffineOpen U).1) :
    reesChartGradedHom I U (reesChartGradedInv I U y) = y := by
  have h := GradedRingHom.congr_fun (reesChartHom_comp_inv I U)
    ((reesSituationModel I).sectionGradedHomInv (siteAffineOpen U) y)
  rw [GradedRingHom.comp_apply, GradedRingHom.id_apply] at h
  change (reesSituationModel I).sectionGradedHom (siteAffineOpen U)
    (reesChartHom I U (reesChartInv I U
      ((reesSituationModel I).sectionGradedHomInv (siteAffineOpen U) y))) = y
  rw [h]
  exact (reesSituationModel I).sectionHom_sectionInv (siteAffineOpen U) y

/-- `reesChartGradedInv` is a left inverse of `reesChartGradedHom`. -/
theorem reesChartGradedInv_comp_hom (U : X.AffineZariskiSite) :
    (reesChartGradedInv I U).comp (reesChartGradedHom I U) =
      GradedRingHom.id (((reesSheafGradedAlgebra I).toGradedAlgebra).grading U) :=
  GradedRingHom.ext (reesChartGradedInv_hom_apply I U)

/-- `reesChartGradedInv` is a right inverse of `reesChartGradedHom`. -/
theorem reesChartGradedHom_comp_inv (U : X.AffineZariskiSite) :
    (reesChartGradedHom I U).comp (reesChartGradedInv I U) =
      GradedRingHom.id ((AlgebraicGeometry.reesSituation I).sectionRingGrading
        (siteAffineOpen U).1) :=
  GradedRingHom.ext (reesChartGradedHom_inv_apply I U)

/-- The homomorphisms `reesChartGradedHom` commute with restriction to a smaller affine open. -/
theorem reesChartGradedHom_comp_res (U V : X.AffineZariskiSite)
    (h : U.toOpens ≤ V.toOpens) :
    (reesChartGradedHom I U).comp (((reesSheafGradedAlgebra I).toGradedAlgebra).res h) =
      ((DCAG.RelativeProj.Situation.chartData (AlgebraicGeometry.reesSituation I)).restrict
        (siteAffineOpen_le h)).comp (reesChartGradedHom I V) := by
  refine GradedRingHom.ext fun x ↦ ?_
  have h1 : reesChartHom I U (((reesSheafGradedAlgebra I).toGradedAlgebra).res h x) =
      DCAG.RelativeProj.Situation.gradedSectionRestriction (reesSituation I)
        (siteAffineOpen U).1 (siteAffineOpen V).1 (siteAffineOpen_le h)
        (reesChartHom I V x) :=
    situationSectionRingEquiv_resRingHom (reesGradedAlgebra I) (reesIsCommutative I)
      (reesVanishesInNegativeDegrees I) (reesIsQuasicoherent I) h x
  have h2 := GradedRingHom.congr_fun
    ((reesSituationModel I).sectionGradedHom_comp_restrict
      (U := siteAffineOpen U) (V := siteAffineOpen V) (siteAffineOpen_le h))
    (reesChartHom I V x)
  rw [GradedRingHom.comp_apply, GradedRingHom.comp_apply] at h2
  refine Eq.trans ?_ h2
  exact congrArg ((reesSituationModel I).sectionGradedHom (siteAffineOpen U)) h1

/-- `reesChartGradedHom` is compatible with the maps from the functions on `U` in degree zero. -/
theorem strZero_comp_reesChartGradedHom (U : X.AffineZariskiSite) :
    ((reesSheafGradedAlgebra I).toGradedAlgebra).strZero U ≫
        CommRingCat.ofHom (reesChartGradedHom I U).gradedZeroRingHom =
      (DCAG.RelativeProj.Situation.chartData
        (AlgebraicGeometry.reesSituation I)).base (siteAffineOpen U) := by
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
  have e1 := ConcreteCategory.congr_hom (strZero_comp_reesChartHom I U) r
  have e2 := ConcreteCategory.congr_hom
    ((reesSituationModel I).sectionRingZeroMap_comp_sectionGradedHom (siteAffineOpen U)) r
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at e1 e2 ⊢
  change ((reesSituationModel I).sectionGradedHom (siteAffineOpen U)).gradedZeroRingHom
    ((reesChartHom I U).gradedZeroRingHom
      ((((reesSheafGradedAlgebra I).toGradedAlgebra).strZero U).hom r)) = _
  rw [e1]
  exact e2

/-! ### The identification with the blowup -/

/-- The charts of the blowup, as charts for the relative `Proj` of `reesSheafGradedAlgebra`. -/
def reesBlowUpChartFamily :
    ChartFamily ((reesSheafGradedAlgebra I).toGradedAlgebra) (AlgebraicGeometry.blowUp I)
      (AlgebraicGeometry.blowUpToBase I) :=
  chartFamily (DCAG.RelativeProj.Situation.chartData (AlgebraicGeometry.reesSituation I))
    ((reesSheafGradedAlgebra I).toGradedAlgebra)
    (reesChartGradedHom I) (reesChartGradedInv I)
    (reesChartGradedInv_comp_hom I) (reesChartGradedHom_comp_inv I)
    (reesChartGradedHom_comp_res I) (strZero_comp_reesChartGradedHom I)

/-- The irrelevant ideal is generated by the image of the irrelevant ideal under
`reesChartGradedInv`. -/
theorem irrelevant_le_map_reesChartGradedInv (U : X.AffineZariskiSite) :
    HomogeneousIdeal.irrelevant (((reesSheafGradedAlgebra I).toGradedAlgebra).grading U) ≤
      (HomogeneousIdeal.irrelevant
        ((AlgebraicGeometry.reesSituation I).sectionRingGrading
          (siteAffineOpen U).1)).map (reesChartGradedInv I U) := by
  refine (HomogeneousIdeal.irrelevant_le _).2 fun n hn x hx ↦ ?_
  rw [← reesChartGradedInv_hom_apply I U x]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ hn
    ((reesChartGradedHom I U).map_mem hx))

/-- The relative `Proj` of `reesSheafGradedAlgebra` is the blowup in `I`. -/
def reesProjBlowUpIso :
    (DCAG.AlgebraicGeometry.RelativeProj.relativeProj (reesSheafGradedAlgebra I)).scheme ≅
      AlgebraicGeometry.blowUp I :=
  (reesBlowUpChartFamily I).iso

/-- Over an affine open, `reesProjBlowUpIso` is `Proj` of `reesChartGradedInv`. -/
theorem chart_reesProjBlowUpIso_hom (U : X.AffineZariskiSite) :
    (DCAG.AlgebraicGeometry.RelativeProj.relativeProj
          (reesSheafGradedAlgebra I)).chart U.toOpens (isAffineOpen_toOpens U) ≫
        (reesProjBlowUpIso I).hom =
      AlgebraicGeometry.Proj.map (reesChartGradedInv I U)
          (irrelevant_le_map_reesChartGradedInv I U) ≫
        DCAG.RelativeProj.Situation.relativeProjChart (AlgebraicGeometry.reesSituation I)
          (siteAffineOpen U) :=
  (reesBlowUpChartFamily I).chart_iso_hom U

end DCAG.Blowup

end
