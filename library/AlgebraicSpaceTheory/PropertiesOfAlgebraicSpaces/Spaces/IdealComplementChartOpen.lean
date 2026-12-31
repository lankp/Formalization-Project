/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealComplementChartOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.LocalOnTarget.Unramified
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitOverComplement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartIdealSheafSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange

/-!
# Open subschemes of a chart off the support of an ideal

Let `ℐ` be a sheaf of ideals on an algebraic space `X` that is cartesian on affine charts, `U` the
complement of its zero locus and `A` an étale chart of `X`. An open subscheme of `A` that does not
meet the support of the ideal sheaf of `ℐ` on `A` is an étale chart of `U`.

## Main results

* `AlgebraicGeometry.Space.range_pointsMap_idealComplementι`: the points of `U` are the unit locus
  of `ℐ`.
* `AlgebraicGeometry.Space.mem_idealUnitLocus_of_le_support_compl`: an open subscheme of `A` off the
  support maps to the unit locus.
* `AlgebraicGeometry.Space.exists_pc_eq_openChart`: it is an étale chart of `U`.

## References

* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
* [Stacks Project, Tag 03IE](https://stacks.math.columbia.edu/tag/03IE)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (I : IdealSheaves B S hS X.1 X.2)

/-- The points of the complement `U` of the zero locus of `ℐ` are the unit locus of `ℐ`. -/
theorem range_pointsMap_idealComplementι :
    Set.range (pointsMap B S hS (idealComplement B S hS X I).1
        (idealComplementι B S hS X I).hom) = idealUnitLocus B S hS X I :=
  range_pointsMap_ι_openSubspaceOfPoints B S hS (idealUnitLocus B S hS X I)

/-- The inclusion of the complement of the zero locus is étale. -/
theorem presheaf_etale_idealComplementι :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (idealComplementι B S hS X I).hom :=
  presheaf_etale_of_isOpenImmersion B S hS
    (isOpenSubspace_idealComplementSubfunctor B S hS X I).2

/-- Points of the charts that two open subschemes of a chart `A` define with the same image in the
scheme of `A` have the same image in `X`. -/
private theorem pointsMap_openChart_eq (A : SmallEtale B S hS X.1) {V W : (chartScheme A).Opens}
    (y : points B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj (openChart B S hS X.1 A V))))
    (q : (BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS X.1).obj (openChart B S hS X.1 A W)))
    (h : (BigFppfOver.toScheme B S hS).map
        (openSubHom ((SmallEtale.toOver B S hS X.1).obj A) W) q =
      (BigFppfOver.toScheme B S hS).map (openSubHom ((SmallEtale.toOver B S hS X.1).obj A) V)
        (pointsToScheme B S hS _ y)) :
    pointsMap B S hS _ (openChart B S hS X.1 A W).1.hom ((pointsEquivScheme B S hS _).symm q) =
      pointsMap B S hS _ (openChart B S hS X.1 A V).1.hom y := by
  have key : pointsMap B S hS _
        (yoneda.map (openSubHom ((SmallEtale.toOver B S hS X.1).obj A) W))
        ((pointsEquivScheme B S hS
          ((SmallEtale.toOver B S hS X.1).obj (openChart B S hS X.1 A W))).symm q) =
      pointsMap B S hS _
        (yoneda.map (openSubHom ((SmallEtale.toOver B S hS X.1).obj A) V)) y := by
    refine injective_pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj A) ?_
    refine (pointsToScheme_pointsMap_yoneda B S hS
      (openSubHom ((SmallEtale.toOver B S hS X.1).obj A) W) _).trans (Eq.trans ?_
        (pointsToScheme_pointsMap_yoneda B S hS
          (openSubHom ((SmallEtale.toOver B S hS X.1).obj A) V) y).symm)
    exact (congrArg ((BigFppfOver.toScheme B S hS).map
      (openSubHom ((SmallEtale.toOver B S hS X.1).obj A) W))
      ((pointsEquivScheme B S hS _).apply_symm_apply q)).trans h
  exact (pointsMap_comp_apply B S hS
    (yoneda.map (openSubHom ((SmallEtale.toOver B S hS X.1).obj A) W)) A.1.hom _).trans
      ((congrArg (pointsMap B S hS _ A.1.hom) key).trans (pointsMap_comp_apply B S hS
        (yoneda.map (openSubHom ((SmallEtale.toOver B S hS X.1).obj A) V)) A.1.hom y).symm)

variable (hI : IsCartesianOnAffineCharts I.toSheafOfModules)

/-- An open subscheme of a chart that does not meet the support of the ideal sheaf of `ℐ` maps to
the unit locus of `ℐ`. -/
theorem mem_idealUnitLocus_of_le_support_compl (A : SmallEtale B S hS X.1)
    {V : (chartScheme A).Opens}
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hI A).support.compl : (chartScheme A).Opens))
    (y : points B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj (openChart B S hS X.1 A V)))) :
    pointsMap B S hS
        (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj (openChart B S hS X.1 A V)))
        (openChart B S hS X.1 A V).1.hom y ∈ idealUnitLocus B S hS X I := by
  have hr (W : (chartScheme A).Opens) : Set.range ((BigFppfOver.toScheme B S hS).map
      (openSubHom ((SmallEtale.toOver B S hS X.1).obj A) W)) = W := by
    rw [toScheme_map_openSubHom]
    exact Scheme.Opens.range_ι W
  obtain ⟨V₀, hxV₀, hV₀⟩ := (mem_support_compl_iff_exists_affineOpen B S hS X I hI A _).1
    (hV ((hr V).le ⟨pointsToScheme B S hS _ y, rfl⟩))
  obtain ⟨q, hq⟩ := (hr V₀.1).ge hxV₀
  exact ⟨openChart B S hS X.1 A V₀.1, hV₀, (pointsEquivScheme B S hS _).symm q,
    pointsMap_openChart_eq B S hS X A y q hq⟩

/-- An open subscheme of a chart that does not meet the support of the ideal sheaf of `ℐ` maps to
the complement of the zero locus. -/
theorem exists_hom_comp_idealComplementι_eq (A : SmallEtale B S hS X.1)
    {V : (chartScheme A).Opens}
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hI A).support.compl : (chartScheme A).Opens)) :
    ∃ g : yoneda.obj ((SmallEtale.toOver B S hS X.1).obj (openChart B S hS X.1 A V)) ⟶
        (idealComplement B S hS X I).1,
      g ≫ (idealComplementι B S hS X I).hom = (openChart B S hS X.1 A V).1.hom := by
  refine (factorsThrough_openSubspace_iff_points B S hS X.2
    (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _)
    (idealComplementSubfunctor B S hS X I)
    (isOpenSubspace_idealComplementSubfunctor B S hS X I)
    (openChart B S hS X.1 A V).1.hom).2 ?_
  rintro z ⟨y, rfl⟩
  exact (range_pointsMap_ι_openSubspaceOfPoints B S hS (idealUnitLocus B S hS X I)).ge
    (mem_idealUnitLocus_of_le_support_compl B S hS X I hI A hV y)

/-- An open subscheme of a chart of `X` that does not meet the support of the ideal sheaf of `ℐ` is
an étale chart of the complement of the zero locus. -/
theorem exists_pc_eq_openChart (A : SmallEtale B S hS X.1)
    {V : (chartScheme A).Opens}
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hI A).support.compl : (chartScheme A).Opens)) :
    ∃ P : SmallEtale B S hS (idealComplement B S hS X I).1,
      pc B S hS X I P = openChart B S hS X.1 A V := by
  obtain ⟨g, hg⟩ := exists_hom_comp_idealComplementι_eq B S hS X I hI A hV
  refine ⟨⟨CostructuredArrow.mk g, ?_⟩, ?_⟩
  · exact presheaf_etale_of_postcomp B S hS (presheaf_etale_idealComplementι B S hS X I)
      (openChart B S hS X.1 A V).property hg
  · exact ObjectProperty.FullSubcategory.ext
      (congrArg (fun α : yoneda.obj ((SmallEtale.toOver B S hS X.1).obj
          (openChart B S hS X.1 A V)) ⟶ X.1 ↦
        (CostructuredArrow.mk α : CostructuredArrow yoneda X.1)) hg)

end AlgebraicGeometry.Space
