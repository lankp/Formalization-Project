/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesChartIdealTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.BlowUpChartCover.Cartier
public import SchemeTheory.Divisors.ReesProjChartAway

/-!
# Ideal sheaves on the two charts of the blowup

Let `I` be an ideal sheaf on a scheme `X` and `a` a section of `I` over an affine open `U`. The
chart of the blowup given by `a` is the spectrum of `Γ(X, U)[I/a]`, and that of the ring of
fractions of degree zero of the Rees algebra. The ideals of an ideal sheaf on the blowup in these
two rings correspond under the isomorphism between them.

## Main results

* `DCAG.Blowup.map_chartΓIso_ideal_eq_map_chartAwayEquiv`

## References

* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.Blowup

variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U)

/-- The spectrum of `Γ(X, U)[I/a]` is affine. -/
theorem isAffineOpen_top_chartRing :
    IsAffineOpen (⊤ : (Spec (.of (DCAG.BlowUpChartCover.chartRing I U a))).Opens) :=
  AlgebraicGeometry.isAffineOpen_top _

/-- The spectrum of the ring of fractions of degree zero is affine. -/
theorem isAffineOpen_top_chartAway :
    IsAffineOpen (⊤ : (Spec (.of (HomogeneousLocalization.Away
      (((reesSheafGradedAlgebra I).toGradedAlgebra).grading (chartSite U))
      (reesSheafDegreeOne I U a)))).Opens) :=
  AlgebraicGeometry.isAffineOpen_top _

/-- The image of an ideal under a composite is the image of its image. -/
private theorem ideal_map_hom_comp {R S T : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T)
    (J : Ideal R) :
    Ideal.map (f ≫ g).hom J = Ideal.map g.hom (Ideal.map f.hom J) := by
  rw [Ideal.map_map, CommRingCat.hom_comp]

/-- The ideal of `Z` in `Γ(X, U)[I/a]` is that of the inverse image of `Z` along the chart. -/
theorem map_chartΓIso_ideal_eq_specMap
    (Z : (AlgebraicGeometry.blowUp I).IdealSheafData) :
    Ideal.map (DCAG.BlowUpChartCover.chartΓIso I U a).hom.hom
        (Z.ideal (DCAG.BlowUpChartCover.chartOpen I U a)) =
      Ideal.map (Scheme.ΓSpecIso
          (.of (DCAG.BlowUpChartCover.chartRing I U a))).hom.hom
        ((Z.comap (DCAG.BlowUpChartCover.chart I U a)).ideal
          ⟨⊤, isAffineOpen_top_chartRing I U a⟩) := by
  have h1 : (Z.comap (DCAG.BlowUpChartCover.chart I U a)).ideal
        ⟨⊤, isAffineOpen_top_chartRing I U a⟩ =
      (Z.ideal (DCAG.BlowUpChartCover.chartOpen I U a)).map
        ((DCAG.BlowUpChartCover.chart I U a).appLE
          (DCAG.BlowUpChartCover.chartOpen I U a).1 ⊤
          (le_of_eq (Scheme.Hom.preimage_opensRange
            (DCAG.BlowUpChartCover.chart I U a)).symm)).hom :=
    DCAG.IdealSheaf.ideal_comap_appLE Z (DCAG.BlowUpChartCover.chart I U a)
      (DCAG.BlowUpChartCover.chartOpen I U a) ⟨⊤, isAffineOpen_top_chartRing I U a⟩
      (le_of_eq (Scheme.Hom.preimage_opensRange
        (DCAG.BlowUpChartCover.chart I U a)).symm)
  rw [h1]
  exact Eq.trans
    (congrArg (fun k : Γ(AlgebraicGeometry.blowUp I,
          (DCAG.BlowUpChartCover.chartOpen I U a).1) ⟶
        CommRingCat.of (DCAG.BlowUpChartCover.chartRing I U a) ↦
      Ideal.map k.hom (Z.ideal (DCAG.BlowUpChartCover.chartOpen I U a)))
      (DCAG.BlowUpChartCover.chartΓIso_hom_eq I U a))
    (ideal_map_hom_comp _ _ _)

/-- For a homomorphism `χ : R ⟶ S`, the map on the global functions of the spectra given by `Spec χ`
is `χ`. -/
theorem map_ΓSpecIso_map_specMap_appLE {R S : CommRingCat.{u}} (χ : R ⟶ S)
    (J : Ideal Γ(Spec R, ⊤)) :
    Ideal.map (Scheme.ΓSpecIso S).hom.hom
        (Ideal.map ((Spec.map χ).appLE ⊤ ⊤ le_rfl).hom J) =
      Ideal.map χ.hom (Ideal.map (Scheme.ΓSpecIso R).hom.hom J) := by
  rw [Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  refine congrArg (fun k : Γ(Spec R, ⊤) ⟶ S ↦ Ideal.map k.hom J) ?_
  rw [show (Spec.map χ).appLE ⊤ ⊤ le_rfl = (Spec.map χ).appTop from
      Scheme.Hom.appLE_eq_app (Spec.map χ),
    Scheme.ΓSpecIso_naturality]

/-- The ideal of `Z` in `Γ(X, U)[I/a]` is the image under `chartAwayEquiv` of its ideal in the ring
of fractions of degree zero of the Rees algebra. -/
theorem map_chartΓIso_ideal_eq_map_chartAwayEquiv
    (Z : (AlgebraicGeometry.blowUp I).IdealSheafData) :
    Ideal.map (DCAG.BlowUpChartCover.chartΓIso I U a).hom.hom
        (Z.ideal (DCAG.BlowUpChartCover.chartOpen I U a)) =
      Ideal.map (chartAwayEquiv I U a).toRingHom
        (Ideal.map (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away
            (((reesSheafGradedAlgebra I).toGradedAlgebra).grading (chartSite U))
            (reesSheafDegreeOne I U a)))).hom.hom
          ((Z.comap (awayChart I U a)).ideal
            ⟨⊤, isAffineOpen_top_chartAway I U a⟩)) := by
  have hcomap : Z.comap (DCAG.BlowUpChartCover.chart I U a) =
      (Z.comap (awayChart I U a)).comap
        (Spec.map (CommRingCat.ofHom (chartAwayEquiv I U a).toRingHom)) := by
    rw [← Scheme.IdealSheafData.comap_comp, specMap_chartAwayEquiv_awayChart]
  have h2 : ((Z.comap (awayChart I U a)).comap
          (Spec.map (CommRingCat.ofHom (chartAwayEquiv I U a).toRingHom))).ideal
        ⟨⊤, isAffineOpen_top_chartRing I U a⟩ =
      ((Z.comap (awayChart I U a)).ideal ⟨⊤, isAffineOpen_top_chartAway I U a⟩).map
        ((Spec.map (CommRingCat.ofHom (chartAwayEquiv I U a).toRingHom)).appLE
          ⊤ ⊤ le_rfl).hom :=
    DCAG.IdealSheaf.ideal_comap_appLE (Z.comap (awayChart I U a))
      (Spec.map (CommRingCat.ofHom (chartAwayEquiv I U a).toRingHom))
      ⟨⊤, isAffineOpen_top_chartAway I U a⟩
      ⟨⊤, isAffineOpen_top_chartRing I U a⟩ le_rfl
  refine Eq.trans (map_chartΓIso_ideal_eq_specMap I U a Z) ?_
  refine Eq.trans (congrArg (Ideal.map (Scheme.ΓSpecIso
      (.of (DCAG.BlowUpChartCover.chartRing I U a))).hom.hom)
    ((congrArg (fun K : (Spec (.of (DCAG.BlowUpChartCover.chartRing I U a))).IdealSheafData ↦
      K.ideal ⟨⊤, isAffineOpen_top_chartRing I U a⟩) hcomap).trans h2)) ?_
  exact map_ΓSpecIso_map_specMap_appLE _ _

end DCAG.Blowup

end
