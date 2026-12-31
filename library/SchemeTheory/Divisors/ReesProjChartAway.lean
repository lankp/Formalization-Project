/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesProjChartAway.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.HomogeneousAwayMapCriteria.Basic
public import SchemeTheory.Divisors.BlowUpChartCover.Cartier
public import SchemeTheory.Divisors.CartierAffineLocalConverse.Basic
public import SchemeTheory.Divisors.ReesProjChartBridge
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic

/-!
# The chart of the blowup as a chart of the relative `Proj`

Let `I` be an ideal sheaf on a scheme `X` and `a` a section of `I` over an affine open `U`. The
chart `Spec Γ(X, U)[I/a]` of the blowup is the chart of the relative `Proj` of the Rees algebra
given by `a` in degree one.

## Main definitions

* `DCAG.Blowup.reesSheafDegreeOne`: the element of degree one given by `a`.
* `DCAG.Blowup.chartAwayEquiv`: the isomorphism of the ring of fractions of degree zero with `Γ(X,
  U)[I/a]`.
* `DCAG.Blowup.awayChart`: the chart of the relative `Proj`.

## Main results

* `DCAG.Blowup.specMap_chartAwayEquiv_awayChart`

## References

* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.ProjPresentation
open DCAG.AlgebraicGeometry.RelativeProj

universe u

namespace DCAG.Blowup

variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U)

/-! ### The element of degree one -/

/-- An affine open of `X` as an object of the affine Zariski site. -/
abbrev chartSite : X.AffineZariskiSite := ⟨U.1, show IsAffineOpen U.1 from U.2⟩

/-- The element of degree one of the Rees algebra over `U` given by `a`. -/
def reesSheafDegreeOne :
    ((reesSheafGradedAlgebra I).toGradedAlgebra).ring (chartSite U) :=
  reesChartGradedInv I (chartSite U) (AlgebraicGeometry.reesDegreeOne I U a).1

/-- The element `reesSheafDegreeOne I U a` has degree one. -/
theorem reesSheafDegreeOne_mem :
    reesSheafDegreeOne I U a ∈
      ((reesSheafGradedAlgebra I).toGradedAlgebra).grading (chartSite U) 1 :=
  Graded.map_mem _ (AlgebraicGeometry.reesDegreeOne I U a).2

/-! ### The ring of the chart -/

/-- The isomorphism of the two models of the Rees algebra over `U` gives a bijection of the rings of
fractions. -/
theorem bijective_awayMap_reesChartGradedInv :
    Function.Bijective (HomogeneousLocalization.Away.map (reesChartGradedInv I (chartSite U))
      (AlgebraicGeometry.reesDegreeOne I U a).1) := by
  constructor
  · refine (DCAG.AlgebraicGeometry.HomogeneousAwayMap.awayMap_injective_iff
      (reesChartGradedInv I (chartSite U)) (AlgebraicGeometry.reesDegreeOne I U a).2).2 ?_
    intro n x _ hx
    obtain rfl : x = 0 := by
      rw [← reesChartGradedHom_inv_apply I (chartSite U) x, hx, map_zero]
    exact ⟨0, mul_zero _⟩
  · refine (DCAG.AlgebraicGeometry.HomogeneousAwayMap.awayMap_surjective_iff
      (reesChartGradedInv I (chartSite U)) (AlgebraicGeometry.reesDegreeOne I U a).2).2 ?_
    intro n b hb
    exact ⟨0, reesChartGradedHom I (chartSite U) b,
      by simpa only [zero_add] using Graded.map_mem (reesChartGradedHom I (chartSite U)) hb,
      by simpa only [pow_zero, one_mul] using reesChartGradedInv_hom_apply I (chartSite U) b⟩

/-- The ring of fractions of degree zero of the Rees algebra over `U` with denominators the powers
of `a` is `Γ(X, U)[I/a]`. -/
def chartAwayEquiv :
    HomogeneousLocalization.Away
        (((reesSheafGradedAlgebra I).toGradedAlgebra).grading (chartSite U))
        (reesSheafDegreeOne I U a) ≃+*
      DCAG.BlowUpChartCover.chartRing I U a :=
  (RingEquiv.ofBijective _ (bijective_awayMap_reesChartGradedInv I U a)).symm.trans
    (AlgebraicGeometry.reesToAffineBlowupEquiv I U a)

/-- The isomorphism `chartAwayEquiv` is compatible with `reesToAffineBlowupEquiv`. -/
theorem chartAwayEquiv_awayMap
    (z : HomogeneousLocalization.Away
      ((AlgebraicGeometry.reesSituation I).sectionRingGrading U.1)
      (AlgebraicGeometry.reesDegreeOne I U a).1) :
    chartAwayEquiv I U a (HomogeneousLocalization.Away.map
        (reesChartGradedInv I (chartSite U)) (AlgebraicGeometry.reesDegreeOne I U a).1 z) =
      AlgebraicGeometry.reesToAffineBlowupEquiv I U a z :=
  congrArg (AlgebraicGeometry.reesToAffineBlowupEquiv I U a)
    ((RingEquiv.ofBijective _ (bijective_awayMap_reesChartGradedInv I U a)).symm_apply_apply z)

/-! ### The chart -/

/-- The chart of the blowup given by `a`, as a chart of the relative `Proj` of the Rees algebra. -/
def awayChart :
    Spec (.of (HomogeneousLocalization.Away
        (((reesSheafGradedAlgebra I).toGradedAlgebra).grading (chartSite U))
        (reesSheafDegreeOne I U a))) ⟶ AlgebraicGeometry.blowUp I :=
  AlgebraicGeometry.Proj.awayι _ (reesSheafDegreeOne I U a) (reesSheafDegreeOne_mem I U a)
      Nat.one_pos ≫
    (DCAG.AlgebraicGeometry.RelativeProj.relativeProj (reesSheafGradedAlgebra I)).chart
        (chartSite U).toOpens (isAffineOpen_toOpens (chartSite U)) ≫
      (DCAG.Blowup.reesProjBlowUpIso I).hom

/-- The chart `Spec Γ(X, U)[I/a]` of the blowup is the chart of the relative `Proj` of
`reesSituation I` given by `a`. -/
theorem chart_eq_specMap_awayι :
    DCAG.BlowUpChartCover.chart I U a =
      Spec.map (CommRingCat.ofHom
          (AlgebraicGeometry.reesToAffineBlowupEquiv I U a).toRingHom) ≫
        AlgebraicGeometry.Proj.awayι
            ((AlgebraicGeometry.reesSituation I).sectionRingGrading U.1)
            (AlgebraicGeometry.reesDegreeOne I U a).1
            (AlgebraicGeometry.reesDegreeOne I U a).2 Nat.one_pos ≫
          DCAG.RelativeProj.Situation.relativeProjChart
            (AlgebraicGeometry.reesSituation I) U := by
  dsimp only [DCAG.BlowUpChartCover.chart,
    DCAG.AlgebraicGeometry.AffineBlowupLift.chartToBlowUp]
  simp only [AlgebraicGeometry.affineBlowupStandardOpenIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.op_hom, Iso.symm_hom, Scheme.Spec_map, Category.assoc,
    RingEquiv.toCommRingCatIso_hom]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (Proj.basicOpenIsoSpec_inv_ι _ _ _ _)))

/-- The chart `awayChart` is the chart of the relative `Proj` of `reesSituation I` given by `a`. -/
theorem awayChart_eq_specMap_awayι :
    awayChart I U a =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map
          (reesChartGradedInv I (chartSite U))
          (AlgebraicGeometry.reesDegreeOne I U a).1)) ≫
        AlgebraicGeometry.Proj.awayι
            ((AlgebraicGeometry.reesSituation I).sectionRingGrading U.1)
            (AlgebraicGeometry.reesDegreeOne I U a).1
            (AlgebraicGeometry.reesDegreeOne I U a).2 Nat.one_pos ≫
          DCAG.RelativeProj.Situation.relativeProjChart
            (AlgebraicGeometry.reesSituation I) U := by
  refine Eq.trans (congrArg (AlgebraicGeometry.Proj.awayι _ (reesSheafDegreeOne I U a)
    (reesSheafDegreeOne_mem I U a) Nat.one_pos ≫ ·)
      (chart_reesProjBlowUpIso_hom I (chartSite U))) ?_
  refine Eq.trans (Category.assoc _ _ _).symm (Eq.trans ?_ (Category.assoc _ _ _))
  congr 1
  exact AlgebraicGeometry.Proj.awayι_comp_map (reesChartGradedInv I (chartSite U))
    (irrelevant_le_map_reesChartGradedInv I (chartSite U)) Nat.one_pos _
    (AlgebraicGeometry.reesDegreeOne I U a).2

/-- Under the isomorphism `chartAwayEquiv`, the chart `awayChart` is the chart `Spec Γ(X, U)[I/a]`
of the blowup. -/
theorem specMap_chartAwayEquiv_awayChart :
    Spec.map (CommRingCat.ofHom (chartAwayEquiv I U a).toRingHom) ≫ awayChart I U a =
      DCAG.BlowUpChartCover.chart I U a := by
  have key : CommRingCat.ofHom (HomogeneousLocalization.Away.map
          (reesChartGradedInv I (chartSite U))
          (AlgebraicGeometry.reesDegreeOne I U a).1) ≫
        CommRingCat.ofHom (chartAwayEquiv I U a).toRingHom =
      CommRingCat.ofHom (AlgebraicGeometry.reesToAffineBlowupEquiv I U a).toRingHom :=
    CommRingCat.hom_ext (RingHom.ext (chartAwayEquiv_awayMap I U a))
  rw [awayChart_eq_specMap_awayι, chart_eq_specMap_awayι]
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  congr 1
  exact Eq.trans (Spec.map_comp _ _).symm (congrArg Spec.map key)

end DCAG.Blowup

end
