/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/SecondCentreExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.ProjQuotientChartIdeal.AwayKernel
public import SchemeTheory.Divisors.ReesChartFraction
public import SchemeTheory.Divisors.ReesChartIdealTransport
public import SchemeTheory.Divisors.ReesPieceCentre
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.ChartKernel
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.FiniteTypePresentationOffSupport

/-!
# A center on a blowup and a center on the base

Let `X` be a quasi-compact and quasi-separated scheme, `I` an ideal sheaf of finite type with blowup
`b : X' ⟶ X` and exceptional divisor `E`, and `Z` an ideal sheaf of finite type on `X'`. There are
`d > 0` and an ideal sheaf `J ≤ I ^ d` of finite type on `X` whose inverse image on `X'` is `E ^ d *
Z`.

## Main results

* `DCAG.Blowup.exists_secondCentre`

## References

* [Stacks Project, Tag 080B](https://stacks.math.columbia.edu/tag/080B)
* [Stacks Project, Tag 0803](https://stacks.math.columbia.edu/tag/0803)
* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.ProjPresentation
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjGradedIdeal
open DCAG.AlgebraicGeometry.ProjChartBaseChange (awayMk_congr)

universe u

namespace DCAG.Blowup

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The ideal of a base change of a closed immersion is the inverse image of its ideal. -/
private theorem ker_eq_comap_ker_of_isPullback' {W Y Z T : Scheme.{u}}
    {p : W ⟶ Y} {q : W ⟶ Z} {f : Y ⟶ T} {j : Z ⟶ T} [IsClosedImmersion j]
    (h : IsPullback p q f j) : p.ker = j.ker.comap f := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j f, ← h.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso]

/-- Equal ideal sheaves have equal inverse images. -/
private theorem comap_congr {Y T : Scheme.{u}} (f : Y ⟶ T) {K L : T.IdealSheafData} (h : K = L) :
    K.comap f = L.comap f :=
  congrArg (fun M : T.IdealSheafData ↦ M.comap f) h

/-- Equal morphisms have equal kernels. -/
private theorem ker_congr {Y T : Scheme.{u}} {f g : Y ⟶ T} (h : f = g) : f.ker = g.ker :=
  congrArg (fun k : Y ⟶ T ↦ k.ker) h

section Chart

variable (I : X.IdealSheafData) {d : ℕ}
  (ℱ : ((reesSheafGradedAlgebra I).piece (d : ℤ)).Submodule)
  (Z : (AlgebraicGeometry.blowUp I).IdealSheafData)
  (pres : DegreeQuotientPresentation (reesSheafGradedAlgebra I)
    (Z.comap (reesProjBlowUpIso I).hom).subschemeι ℱ)
  (U : X.affineOpens) (a : I.ideal U)

/-- The map on `Proj` over `U` given by the graded quotient of the Rees algebra. -/
private abbrev presChartMap :
    AlgebraicGeometry.Proj (pres.target.grading (chartSite U).toOpens) ⟶
      AlgebraicGeometry.Proj ((reesSheafGradedAlgebra I).grading (chartSite U).toOpens) :=
  AlgebraicGeometry.Proj.map (pres.hom.sectionHom (chartSite U).toOpens)
    (DCAG.AlgebraicGeometry.ProjBundleSurjection.irrelevant_le_map_sectionHom
      pres.surjective (isAffineOpen_toOpens (chartSite U)))

/-- `presChartMap` is a closed immersion. -/
private theorem isClosedImmersion_presChartMap :
    IsClosedImmersion (presChartMap I ℱ Z pres U) := by
  have h := DCAG.AlgebraicGeometry.ProjBundleSurjection.isClosedImmersion_chartMap
    pres.surjective (chartSite U).toOpens (isAffineOpen_toOpens (chartSite U))
  rwa [DCAG.AlgebraicGeometry.ProjBundleSurjection.chartMap_eq_map] at h

/-- The ideal of `Z` on the chart of the relative `Proj` over `U` is the kernel of `presChartMap`.
-/
private theorem comap_chart_eq_ker_presChartMap :
    (Z.comap (reesProjBlowUpIso I).hom).comap
        ((relativeProj (reesSheafGradedAlgebra I)).chart (chartSite U).toOpens
          (isAffineOpen_toOpens (chartSite U))) = (presChartMap I ℱ Z pres U).ker := by
  have := DCAG.AlgebraicGeometry.ProjBundleSurjection.isClosedImmersion_map pres.surjective
  have h1 : Z.comap (reesProjBlowUpIso I).hom =
      (DCAG.AlgebraicGeometry.ProjBundleSurjection.map pres.surjective).ker :=
    (Scheme.IdealSheafData.ker_subschemeι (Z.comap (reesProjBlowUpIso I).hom)).symm.trans
      ((ker_congr pres.iso_comp).symm.trans (Scheme.Hom.ker_comp_of_isIso pres.iso.hom _))
  have h2 : (DCAG.AlgebraicGeometry.ProjBundleSurjection.chartMap pres.surjective
        (chartSite U).toOpens (isAffineOpen_toOpens (chartSite U))).ker =
      (DCAG.AlgebraicGeometry.ProjBundleSurjection.map pres.surjective).ker.comap
        ((relativeProj (reesSheafGradedAlgebra I)).chart (chartSite U).toOpens
          (isAffineOpen_toOpens (chartSite U))) :=
    ker_eq_comap_ker_of_isPullback'
      (DCAG.AlgebraicGeometry.ProjBundleSurjection.isPullback_chart pres.surjective
        (chartSite U).toOpens (isAffineOpen_toOpens (chartSite U))).flip
  refine Eq.trans (comap_congr _ h1) ?_
  exact h2.symm.trans (ker_congr
    (DCAG.AlgebraicGeometry.ProjBundleSurjection.chartMap_eq_map pres.surjective
      (chartSite U).toOpens (isAffineOpen_toOpens (chartSite U))))

/-- The ideal of `Z` on the chart given by `a` is the inverse image of the kernel of `presChartMap`.
-/
private theorem comap_awayChart_eq :
    Z.comap (awayChart I U a) =
      (presChartMap I ℱ Z pres U).ker.comap
        (AlgebraicGeometry.Proj.awayι
          (((reesSheafGradedAlgebra I).toGradedAlgebra).grading (chartSite U))
          (reesSheafDegreeOne I U a) (reesSheafDegreeOne_mem I U a) Nat.one_pos) := by
  have h0 : Z.comap (awayChart I U a) =
      ((Z.comap (reesProjBlowUpIso I).hom).comap
          ((relativeProj (reesSheafGradedAlgebra I)).chart (chartSite U).toOpens
            (isAffineOpen_toOpens (chartSite U)))).comap
        (AlgebraicGeometry.Proj.awayι
          (((reesSheafGradedAlgebra I).toGradedAlgebra).grading (chartSite U))
          (reesSheafDegreeOne I U a) (reesSheafDegreeOne_mem I U a) Nat.one_pos) :=
    (Scheme.IdealSheafData.comap_comp Z _ _).trans
      (comap_congr _ (Scheme.IdealSheafData.comap_comp Z _ _))
  exact h0.trans (comap_congr _ (comap_chart_eq_ker_presChartMap I ℱ Z pres U))

/-- The ideal of `Z` on the chart given by `a` is the kernel of the map of homogeneous
localizations. -/
private theorem map_ΓSpecIso_ideal_comap_awayChart :
    Ideal.map (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away
          (((reesSheafGradedAlgebra I).toGradedAlgebra).grading (chartSite U))
          (reesSheafDegreeOne I U a)))).hom.hom
        ((Z.comap (awayChart I U a)).ideal ⟨⊤, isAffineOpen_top_chartAway I U a⟩) =
      RingHom.ker (HomogeneousLocalization.Away.map
        (pres.hom.sectionHom (chartSite U).toOpens) (reesSheafDegreeOne I U a)) := by
  have := isClosedImmersion_presChartMap I ℱ Z pres U
  have : QuasiCompact (presChartMap I ℱ Z pres U) := inferInstance
  refine Eq.trans (congrArg (fun K : (Spec (.of (HomogeneousLocalization.Away
        (((reesSheafGradedAlgebra I).toGradedAlgebra).grading (chartSite U))
        (reesSheafDegreeOne I U a)))).IdealSheafData ↦
      Ideal.map (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away
          (((reesSheafGradedAlgebra I).toGradedAlgebra).grading (chartSite U))
          (reesSheafDegreeOne I U a)))).hom.hom
        (K.ideal ⟨⊤, isAffineOpen_top_chartAway I U a⟩))
    (comap_awayChart_eq I ℱ Z pres U a)) ?_
  exact DCAG.ProjAwayKernel.map_ΓSpecIso_ideal_comap_awayι
    (pres.hom.sectionHom (chartSite U).toOpens) _ (reesSheafDegreeOne_mem I U a) Nat.one_pos

/-- The fraction `y / a ^ d`, for a section `y` of degree `d`, does not change under
`reesChartGradedHom` followed by its inverse. -/
private theorem awayMk_reesChartGradedInv_hom
    (y : Γ((reesSheafGradedAlgebra I).piece (d : ℤ), (chartSite U).toOpens))
    (hw : reesChartGradedInv I (chartSite U) (reesChartGradedHom I (chartSite U)
          (DirectSum.of ((reesSheafGradedAlgebra I).sectionPieces (chartSite U).toOpens) d y)) ∈
        ((reesSheafGradedAlgebra I).toGradedAlgebra).grading (chartSite U) (d • 1)) :
    HomogeneousLocalization.Away.mk
        (((reesSheafGradedAlgebra I).toGradedAlgebra).grading (chartSite U))
        (reesSheafDegreeOne_mem I U a) d
        (reesChartGradedInv I (chartSite U) (reesChartGradedHom I (chartSite U)
          (DirectSum.of ((reesSheafGradedAlgebra I).sectionPieces (chartSite U).toOpens) d y)))
        hw =
      HomogeneousLocalization.Away.mk
        (((reesSheafGradedAlgebra I).toGradedAlgebra).grading (chartSite U))
        (reesSheafDegreeOne_mem I U a) d
        (DirectSum.of ((reesSheafGradedAlgebra I).sectionPieces (chartSite U).toOpens) d y)
        (of_mem_grading_smul_one (reesSheafGradedAlgebra I) (chartSite U).toOpens y) :=
  awayMk_congr _ _ _ _ _ (reesChartGradedInv_hom_apply I (chartSite U) _)

/-- The fraction of a section `x` of degree `d` by `a ^ d` is `x / a ^ d` in `Γ(X, U)[I/a]`. -/
private theorem chartAwayEquiv_awayMk_of
    (y : Γ((reesSheafGradedAlgebra I).piece (d : ℤ), (chartSite U).toOpens)) :
    chartAwayEquiv I U a
        (HomogeneousLocalization.Away.mk
          ((reesSheafGradedAlgebra I).grading (chartSite U).toOpens)
          (reesSheafDegreeOne_mem I U a) d
          (DirectSum.of ((reesSheafGradedAlgebra I).sectionPieces (chartSite U).toOpens) d y)
          (of_mem_grading_smul_one (reesSheafGradedAlgebra I) (chartSite U).toOpens y)) =
      _root_.affineBlowupAlgebra.fraction (S := Localization.Away (a : Γ(X, U.1)))
        (I.ideal U) (a : Γ(X, U.1)) d
        ⟨reesPieceAmbient I (d : ℤ) U.1 y,
          reesPieceAmbient_mem_affine I (d : ℤ) (Int.natCast_nonneg d) U y⟩ := by
  have hx : reesChartGradedHom I (chartSite U)
      (DirectSum.of ((reesSheafGradedAlgebra I).sectionPieces (chartSite U).toOpens) d y) ∈
      (AlgebraicGeometry.reesSituation I).sectionRingGrading U.1 d :=
    Graded.map_mem _
      ((reesSheafGradedAlgebra I).of_mem_grading (chartSite U).toOpens y)
  have hx' : reesChartGradedHom I (chartSite U)
      (DirectSum.of ((reesSheafGradedAlgebra I).sectionPieces (chartSite U).toOpens) d y) ∈
      (AlgebraicGeometry.reesSituation I).sectionRingGrading U.1 (d • 1) := by
    simpa using hx
  have h1 := HomogeneousLocalization.Away.map_mk (reesChartGradedInv I (chartSite U))
    (AlgebraicGeometry.reesDegreeOne I U a).1 (AlgebraicGeometry.reesDegreeOne I U a).2 d
    (reesChartGradedHom I (chartSite U)
      (DirectSum.of ((reesSheafGradedAlgebra I).sectionPieces (chartSite U).toOpens) d y)) hx'
  have h2 := awayMk_reesChartGradedInv_hom I U a y
    (Graded.map_mem (reesChartGradedInv I (chartSite U)) hx')
  refine Eq.trans (congrArg (chartAwayEquiv I U a) (h2.symm.trans h1.symm)) ?_
  refine Eq.trans (chartAwayEquiv_awayMap I U a _) ?_
  refine Eq.trans (reesToAffineBlowupEquiv_awayMk I U a d _ hx) ?_
  exact congrArg (fun w : ↥(I.ideal U ^ d) ↦
      _root_.affineBlowupAlgebra.fraction (S := Localization.Away (a : Γ(X, U.1)))
        (I.ideal U) (a : Γ(X, U.1)) d w)
    (Subtype.ext (reesToBase_reesChartGradedHom_of I U d y))

/-- The function given by a section of `ℱ` is the one given by the section of the Rees algebra. -/
private theorem reesPieceAmbient_eq_structureAppₗ (s : ℱ.toSubmodule.obj (op U.1)) :
    reesPieceAmbient I (d : ℤ) U.1 s.1 = structureAppₗ (reesSubmoduleHom I ℱ) U.1 s := rfl

include pres in
/-- The ideal of `Z` on the chart given by `a` is generated by the fractions `x / a ^ d`, for the
sections `x` of `ℱ`. -/
private theorem map_chartΓIso_ideal_eq_span
    (hqc : ((ℱ.toSheafOfModules : X.Modules)).IsQuasicoherent)
    (hmem : ∀ x : Γ(ℱ.toSheafOfModules, U.1),
      structureAppₗ (reesSubmoduleHom I ℱ) U.1 x ∈ I.ideal U ^ d) :
    Ideal.map (DCAG.BlowUpChartCover.chartΓIso I U a).hom.hom
        (Z.ideal (DCAG.BlowUpChartCover.chartOpen I U a)) =
      Ideal.span (Set.range fun x : Γ(ℱ.toSheafOfModules, U.1) ↦
        _root_.affineBlowupAlgebra.fraction (S := Localization.Away (a : Γ(X, U.1)))
          (I.ideal U) (a : Γ(X, U.1)) d
          ⟨structureAppₗ (reesSubmoduleHom I ℱ) U.1 x, hmem x⟩) := by
  refine Eq.trans (map_chartΓIso_ideal_eq_map_chartAwayEquiv I U a Z) ?_
  refine Eq.trans (congrArg (fun J : Ideal (HomogeneousLocalization.Away
        (((reesSheafGradedAlgebra I).toGradedAlgebra).grading (chartSite U))
        (reesSheafDegreeOne I U a)) ↦
      Ideal.map (chartAwayEquiv I U a).toRingHom J)
    ((map_ΓSpecIso_ideal_comap_awayChart I ℱ Z pres U a).trans
      (ker_awayMap_sectionHom_eq_span_degreeOne (reesSheafGradedAlgebra I) ℱ pres.hom hqc
        pres.kernel (isAffineOpen_toOpens (chartSite U))
        (reesSheafDegreeOne_mem I U a)))) ?_
  refine Eq.trans (Ideal.map_span (chartAwayEquiv I U a).toRingHom _) ?_
  exact congrArg Ideal.span ((Set.range_comp _ _).symm.trans
    (congrArg Set.range (funext fun s ↦ (chartAwayEquiv_awayMk_of I U a s.1).trans
      (congrArg (fun w : ↥(I.ideal U ^ d) ↦
          _root_.affineBlowupAlgebra.fraction (S := Localization.Away (a : Γ(X, U.1)))
            (I.ideal U) (a : Γ(X, U.1)) d w)
        (Subtype.ext (reesPieceAmbient_eq_structureAppₗ I ℱ U s))))))

end Chart

/-- Let `X` be quasi-compact and quasi-separated, `I` an ideal sheaf of finite type and `Z` an ideal
sheaf of finite type on the blowup in `I`, with exceptional divisor `E`. There are `d > 0` and an
ideal sheaf `J ≤ I ^ d` of finite type whose inverse image is `E ^ d * Z`. -/
theorem exists_secondCentre [CompactSpace X] [QuasiSeparatedSpace X]
    (I : X.IdealSheafData) (hI : I.IsFiniteType)
    (Z : (AlgebraicGeometry.blowUp I).IdealSheafData) (hZft : Z.IsFiniteType) :
    ∃ (d : ℕ) (J : X.IdealSheafData), 0 < d ∧ J.IsFiniteType ∧ J ≤ I ^ d ∧
      J.comap (AlgebraicGeometry.blowUpToBase I) =
        AlgebraicGeometry.exceptionalIdeal I ^ d * Z := by
  have hWft : (Z.comap (reesProjBlowUpIso I).hom).IsFiniteType := hZft.comap _
  have hfp : AlgebraicGeometry.FinitePresentation
      (Z.comap (reesProjBlowUpIso I).hom).subschemeι := by
    rw [AlgebraicGeometry.finitePresentation_iff_fg_ker,
      Scheme.IdealSheafData.ker_subschemeι]
    exact hWft
  have : QuasiCompact (relativeProj (reesSheafGradedAlgebra I)).toBase :=
    quasiCompact_relativeProj_reesSheafGradedAlgebra_toBase I hI
  obtain ⟨d, hd, ℱ, hqc, hft, -, ⟨pres⟩⟩ :=
    DCAG.AlgebraicGeometry.RelativeProjTwists.exists_finiteType_presentation_supp
      (reesSheafGradedAlgebra I) (Z.comap (reesProjBlowUpIso I).hom).subschemeι (⊥ : X.Opens)
      hfp (by simp) (by simp)
      (fun n ↦ isFiniteType_reesSheafGradedAlgebra_piece I hI n)
  have := hqc
  have := hft
  refine ⟨d, reesCentre I ℱ, hd, isFiniteType_reesCentre I ℱ, reesCentre_le_pow I ℱ, ?_⟩
  rw [comap_reesCentre_eq_exceptionalIdeal_pow_mul_iff I ℱ Z]
  intro U a
  exact map_chartΓIso_ideal_eq_span I ℱ Z pres U a hqc
    (fun x ↦ DCAG.BlowUpChartCover.ideal_le_ideal_pow I (reesCentre_le_pow I ℱ) U
      (DCAG.BlowUpChartCover.structureAppₗ_mem_idealSheafDataOfHom
        (reesSubmoduleHom I ℱ) U x))

end DCAG.Blowup

end
