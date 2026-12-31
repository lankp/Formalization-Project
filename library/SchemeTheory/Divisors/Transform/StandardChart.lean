/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Transform/StandardChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.ReesAlgebra.AffineCharts

/-!
# The standard affine charts of a blowup

The blowup of a scheme `X` in a quasi-coherent ideal `I` is covered by the spectra of the affine
blowup algebras `Γ(X, U)[I(U)/a]`, for `U` an affine open of `X` and `a` a section of `I(U)`.

## Main definitions

* `AlgebraicGeometry.blowUpAffineChartRing`: the ring `Γ(X, U)[I(U)/a]`.
* `AlgebraicGeometry.blowUpAffineChart`: the chart, an open immersion into the blowup.
* `AlgebraicGeometry.blowUpAffineChartCover`: the open cover of the blowup by the charts.

## Main results

* `AlgebraicGeometry.blowUpAffineChart_comp_blowUpToBase`: the morphism of a chart to `X`.
* `AlgebraicGeometry.exists_mem_range_blowUpAffineChart`: the charts cover the blowup.

## References

* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The affine blowup algebra `Γ(X, U)[I(U)/a]`, for `U` an affine open and `a` a section of `I(U)`.
-/
abbrev blowUpAffineChartRing (U : X.affineOpens) (a : I.ideal U) : Type u :=
  affineBlowupAlgebra (I.ideal U) (a : X.presheaf.obj (.op U.1))
    (Localization.Away (a : X.presheaf.obj (.op U.1)))

/-- The morphism from the `Proj` of the Rees algebra over an affine open to the blowup is an open
immersion. -/
instance isOpenImmersion_relativeProjChart_reesSituation (U : X.affineOpens) :
    IsOpenImmersion (DCAG.RelativeProj.Situation.relativeProjChart (reesSituation I) U) :=
  MorphismProperty.of_isPullback
    (DCAG.RelativeProj.Situation.relativeProjChart_isPullback (reesSituation I) U).flip
    inferInstance

/-- The chart `Spec Γ(X, U)[I(U)/a] ⟶ blowUp I`, for `U` an affine open and `a` a section of `I(U)`.
-/
def blowUpAffineChart (U : X.affineOpens) (a : I.ideal U) :
    Spec (.of (blowUpAffineChartRing I U a)) ⟶ blowUp I :=
  letI := (reesSituation I).sectionRingGradedRing U.1
  letI := (reesSituation I).sectionRingGradingGradedRing U.1
  (affineBlowupStandardOpenIso I U a).hom ≫
    (Proj.basicOpen ((reesSituation I).sectionRingGrading U.1) (reesDegreeOne I U a).1).ι ≫
      DCAG.RelativeProj.Situation.relativeProjChart (reesSituation I) U

/-- The chart `blowUpAffineChart I U a` is an open immersion. -/
instance isOpenImmersion_blowUpAffineChart (U : X.affineOpens) (a : I.ideal U) :
    IsOpenImmersion (blowUpAffineChart I U a) := by
  let := (reesSituation I).sectionRingGradedRing U.1
  let := (reesSituation I).sectionRingGradingGradedRing U.1
  dsimp only [blowUpAffineChart]
  infer_instance

/-- The composite of a chart with the blowup morphism is `Spec` of the canonical map
`Γ(X, U) → Γ(X, U)[I(U)/a]` followed by the inclusion of `U`. -/
theorem blowUpAffineChart_comp_blowUpToBase (U : X.affineOpens) (a : I.ideal U) :
    blowUpAffineChart I U a ≫ blowUpToBase I =
      Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.obj (.op U.1))
        (blowUpAffineChartRing I U a))) ≫ U.2.isoSpec.inv ≫ U.1.ι := by
  let := (reesSituation I).sectionRingGradedRing U.1
  let := (reesSituation I).sectionRingGradingGradedRing U.1
  have hw := (DCAG.RelativeProj.Situation.relativeProjChart_isPullback
    (reesSituation I) U).w
  have hover := affineBlowupStandardOpenIso_over I U a
  change ((affineBlowupStandardOpenIso I U a).hom ≫
    (Proj.basicOpen ((reesSituation I).sectionRingGrading U.1) (reesDegreeOne I U a).1).ι ≫
      DCAG.RelativeProj.Situation.relativeProjChart (reesSituation I) U) ≫
        blowUpToBase I = _
  rw [Category.assoc, Category.assoc, hw, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun k ↦ k ≫ U.1.ι)
    (by simpa only [Category.assoc] using hover)

/-- A point of the blowup over an affine open `U` lies in the chart of a section of `I(U)`. -/
theorem exists_mem_range_blowUpAffineChart_of_mem (U : X.affineOpens) (x : blowUp I)
    (hx : x ∈ blowUpToBase I ⁻¹ᵁ U.1) :
    ∃ a : I.ideal U, x ∈ Set.range (blowUpAffineChart I U a) := by
  let := (reesSituation I).sectionRingGradedRing U.1
  let := (reesSituation I).sectionRingGradingGradedRing U.1
  have hxchart : x ∈ ⋃ a : I.ideal U,
      Set.range ((Proj.basicOpen ((reesSituation I).sectionRingGrading U.1)
        (reesDegreeOne I U a).1).ι ≫
        DCAG.RelativeProj.Situation.relativeProjChart (reesSituation I) U) := by
    rw [blownUpAffine_chart_cover I U]
    exact hx
  obtain ⟨a, z, hz⟩ := Set.mem_iUnion.mp hxchart
  refine ⟨a, (affineBlowupStandardOpenIso I U a).inv z, ?_⟩
  change DCAG.RelativeProj.Situation.relativeProjChart (reesSituation I) U
    ((Proj.basicOpen ((reesSituation I).sectionRingGrading U.1)
      (reesDegreeOne I U a).1).ι
      ((affineBlowupStandardOpenIso I U a).hom
        ((affineBlowupStandardOpenIso I U a).inv z))) = x
  rw [show (affineBlowupStandardOpenIso I U a).hom
    ((affineBlowupStandardOpenIso I U a).inv z) = z from
      congrArg (fun f ↦ f z) (affineBlowupStandardOpenIso I U a).inv_hom_id]
  exact hz

/-- Every point of the blowup lies in a chart. -/
theorem exists_mem_range_blowUpAffineChart (x : blowUp I) :
    ∃ (U : X.affineOpens) (a : I.ideal U), x ∈ Set.range (blowUpAffineChart I U a) := by
  obtain ⟨y, hy⟩ := X.affineCover.covers (blowUpToBase I x)
  refine ⟨⟨(X.affineCover.f (X.affineCover.idx (blowUpToBase I x))).opensRange,
    isAffineOpen_opensRange _⟩, ?_⟩
  exact exists_mem_range_blowUpAffineChart_of_mem I _ x ⟨y, hy⟩

/-- The element of degree one of the Rees algebra given by the zero section of `I(U)` is zero. -/
theorem reesDegreeOne_zero' (U : X.affineOpens) : reesDegreeOne I U (0 : I.ideal U) = 0 := by
  have he : ((reesAlgebraData I).pieceEquiv 1 (by lia) U).symm
      ⟨(0 : X.presheaf.obj (.op U.1)), by simp⟩ = 0 :=
    ((reesAlgebraData I).pieceEquiv 1 (by lia) U).injective (Subtype.ext (by simp))
  exact Subtype.ext ((congrArg (DirectSum.of ((reesSituation I).sectionPieces U.1) 1) he).trans
    (map_zero _))

/-- The chart of the zero section of `I(U)` is empty. -/
theorem isEmpty_spec_blowUpAffineChartRing_of_eq_zero (U : X.affineOpens) (a : I.ideal U)
    (ha : (a : X.presheaf.obj (.op U.1)) = 0) :
    IsEmpty (Spec (.of (blowUpAffineChartRing I U a))) := by
  let := (reesSituation I).sectionRingGradedRing U.1
  let := (reesSituation I).sectionRingGradingGradedRing U.1
  refine ⟨fun w ↦ ?_⟩
  have hz : (reesDegreeOne I U a).1 = 0 := by
    rw [show a = 0 from Subtype.ext ha, reesDegreeOne_zero', ZeroMemClass.coe_zero]
  have hbot : ∀ p : Proj ((reesSituation I).sectionRingGrading U.1),
      p ∉ Proj.basicOpen ((reesSituation I).sectionRingGrading U.1)
        (reesDegreeOne I U a).1 := by
    rw [hz]
    intro p
    simp
  exact hbot _ ((affineBlowupStandardOpenIso I U a).hom w).2

/-- The open cover of the blowup by the charts `blowUpAffineChart I U a`. -/
def blowUpAffineChartCover : (blowUp I).OpenCover :=
  Scheme.Cover.mkOfCovers (J := Σ U : X.affineOpens, I.ideal U)
    (fun j ↦ Spec (.of (blowUpAffineChartRing I j.1 j.2)))
    (fun j ↦ blowUpAffineChart I j.1 j.2)
    (fun x ↦ by
      obtain ⟨U, a, z, hz⟩ := exists_mem_range_blowUpAffineChart I x
      exact ⟨⟨U, a⟩, z, hz⟩)
    (fun _ ↦ inferInstance)

end AlgebraicGeometry

end
