/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupPropernessReesChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSite
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceExistence
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcTargetLocalityTransfer
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupDominating
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAffineChartRees
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAffineChartReesUnconditional
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.BlowupPropernessAndStrictTransformImage
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.EtaleCohomology.RecoveringMorphisms.RingedSiteHom
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Contains
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAnyCentre

/-!
# Properness of a blowup of an algebraic space

The blowup of an algebraic space in a closed subspace of finite presentation is proper (Stacks
085Z).

## Main results

* `AlgebraicGeometry.Space.fg_ideal_reesChartIdeal_preimage`: a centre of finite presentation cuts
  out an ideal of finite type on every scheme chart.
* `AlgebraicGeometry.Space.isProper_of_isBlowupAlong_of_isFinitePresentation`: the blowup in a
  closed subspace of finite presentation is proper.
* `AlgebraicGeometry.Space.IsAdmissibleBlowup.isProper`: an admissible blowup is proper.

## References

* [Stacks Project, Tag 085Z](https://stacks.math.columbia.edu/tag/085Z)
* [Stacks Project, Tag 083R](https://stacks.math.columbia.edu/tag/083R)
* [Stacks Project, Tag 084Q](https://stacks.math.columbia.edu/tag/084Q)
* [Stacks Project, Tag 085R](https://stacks.math.columbia.edu/tag/085R)
* [Stacks Project, Tag 085S](https://stacks.math.columbia.edu/tag/085S)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X X' : AlgebraicSpaces B S hS}

/-- A proper morphism precomposed with an isomorphism is proper. -/
private theorem isProper_of_iso_comp_eq {W W' Y : AlgebraicSpaces B S hS} (e : W ≅ W')
    {f : W' ⟶ Y} {g : W ⟶ Y} (hf : IsProper B S hS f.hom) (he : e.hom ≫ f = g) :
    IsProper B S hS g.hom := by
  have h : properProperty B S hS (e.hom ≫ f) :=
    MorphismProperty.RespectsIso.precomp (properProperty B S hS) e.hom f hf
  rw [he] at h
  exact h

/-- Let `Z` be a closed subspace of `X` with inclusion of finite presentation, and `a : V ⟶ X` a
morphism from a scheme.  Then the ideal that the inverse image of `Z` cuts out on `V` is finitely
generated over every affine open (Stacks 084Q). -/
theorem fg_ideal_reesChartIdeal_preimage (Z : ClosedSubspaces B S hS X.1)
    (hfp : IsFinitePresentation B S hS Z.1.ι) (V : BigFppfOver B S hS)
    (a : schemeSpace V ⟶ X)
    (A : ((BigFppfOver.toScheme B S hS).obj V).affineOpens) :
    ((reesChartIdeal (centreIdeal (preimageClosedSubspace a Z))
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ _)
        (selfPresentation B S hS V)).ideal A).FG := by
  rw [← ker_rep_snd_eq_reesChartIdeal B S hS (schemeSpace V) (preimageClosedSubspace a Z)
    (selfPresentation B S hS V)]
  refine (isFinitePresentation_iff_fg_ker_of_surjectiveEtaleChart B S hS
    (Z := ⟨(preimageClosedSubspace a Z).1.toFunctor, (preimageClosedSubspace a Z).2.1⟩)
    (X := schemeSpace V) (ObjectProperty.homMk (preimageClosedSubspace a Z).1.ι)
    (preimageClosedSubspace a Z).2.2 (selfPresentation B S hS V).etale
    (selfPresentation B S hS V).surjective).mp ?_ A
  exact isFinitePresentation_ι_preimage a Z hfp

/-- Let `Z` be a closed subspace of `X` with inclusion of finite presentation, and `a : V ⟶ X` a
morphism from a scheme.  Then the relative `Proj` of the Rees algebra of the inverse image of `Z` is
proper over `V`. -/
private theorem isProper_toScheme_map_reesProjChartHom (Z : ClosedSubspaces B S hS X.1)
    (hfp : IsFinitePresentation B S hS Z.1.ι) (V : BigFppfOver B S hS) (a : schemeSpace V ⟶ X)
    (hcU : B.Contains (reesChartSituation (centreIdeal (preimageClosedSubspace a Z))
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ _)
        (selfPresentation B S hS V)).relativeProj) :
    _root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map
      (reesProjChartHom (centreIdeal (preimageClosedSubspace a Z))
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ _)
          (selfPresentation B S hS V) hcU)) := by
  rw [toScheme_map_reesProjChartHom, ← DCAG.Blowup.reesSituationBlowUpIso_hom_blowUpToBase]
  exact MorphismProperty.RespectsIso.precomp
    (@_root_.AlgebraicGeometry.IsProper.{u} : MorphismProperty Scheme.{u})
    (DCAG.Blowup.reesSituationBlowUpIso (reesChartIdeal
      (centreIdeal (preimageClosedSubspace a Z))
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ _)
        (selfPresentation B S hS V))).hom _
    (_root_.AlgebraicGeometry.isProper_blowUpToBase_of_fg _
      (fg_ideal_reesChartIdeal_preimage B S hS Z hfp V a))

/-- The blowup of an algebraic space in a closed subspace with inclusion of finite presentation is
proper. -/
@[stacks 085Z]
theorem isProper_of_isBlowupAlong_of_isFinitePresentation (Z : ClosedSubspaces B S hS X.1)
    (b : X' ⟶ X) (hfp : IsFinitePresentation B S hS Z.1.ι) (hb : IsBlowupAlong B S hS Z b) :
    IsProper B S hS b.hom := by
  let P := presentationOfIsAlgebraicSpace B S hS X.1 X.2
  let a : schemeSpace P.U ⟶ X := ObjectProperty.homMk P.toSpace
  have ha : IsEtale B S hS a.hom := (isEtale_iff_presheaf_of_yoneda B S hS P.toSpace).2 P.etale
  have hcU := contains_relativeProj_reesChartSituation (centreIdeal (preimageClosedSubspace a Z))
    (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ _) (selfPresentation B S hS P.U)
  obtain ⟨e, he⟩ := exists_iso_schemeSpace_reesProjChart_of_isEtale hb P.U ha hcU
    (contains_relativeProj_reesRelationSituation _ _ _)
    (contains_relativeProj_reesDoubleSituation _ _ _)
    (AlgebraicSpaces.isPullback_fiberProduct B S hS a b)
  refine ((isProper_tfae B S hS X'.2 X.2 b.hom).out 4 1).mp ?_
  exact ⟨P.U, a.hom, isSurjective_of_presheafSurjective B S hS P.toSpace P.surjective, ha,
    isProper_of_iso_comp_eq B S hS e (isProper_yoneda_map B S hS _
      (isProper_toScheme_map_reesProjChartHom B S hS Z hfp P.U a hcU)) he⟩

/-- A `U`-admissible blowup is proper. -/
theorem IsAdmissibleBlowup.isProper {U : OpenSubspaces B S hS X.1} {b : X' ⟶ X}
    (hb : IsAdmissibleBlowup B S hS U b) : IsProper B S hS b.hom := by
  obtain ⟨Z, hfp, -, hbl⟩ := hb
  exact isProper_of_isBlowupAlong_of_isFinitePresentation B S hS Z b hfp hbl

end AlgebraicGeometry.Space

end
