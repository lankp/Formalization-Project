/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/ChartCompactification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.CechCohomologyInTheDerivedCategory
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceProper
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.StandardAffineChart
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace
public import SchemeTheory.LimitsOfSchemes.SituationProjective
public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.Charts
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.ProjectiveSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.HProjective
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Ample
public import SchemeTheory.Varieties.AmpleCurve.Basic
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Projective compactifications of affine schemes of finite type

## Main results

* `AlgebraicGeometry.exists_isOpenImmersion_isProjectiveMorphism_of_isAffine_toSpec`: an affine
  scheme of finite type over `Spec R` is an open subscheme of a projective one.

## References

* [Stacks Project, Tag 01WA](https://stacks.math.columbia.edu/tag/01WA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- An affine scheme locally of finite type over `Spec R` is H-quasi-projective. -/
theorem isHQuasiProjective_of_isAffine_toSpec {R : CommRingCat.{u}} {W : Scheme.{u}}
    [IsAffine W] (g : W ⟶ Spec R) [LocallyOfFiniteType g] : IsHQuasiProjective g := by
  obtain ⟨m, j, hj, hjS⟩ := exists_isImmersion_projectiveSpaceOver_of_isAffine g
  have hqs : QuasiSeparatedSpace (projectiveSpaceOver m (Spec R)) :=
    DCAG.ProjectiveCohomology.quasiSeparatedSpace_projectiveSpaceOverRing m R
  exact ⟨m, j, hj, quasiCompact_of_compactSpace j, hjS⟩

/-- An affine scheme locally of finite type over `Spec R` is an open subscheme of a scheme that is
H-projective over `Spec R`. -/
@[ega "III 5.2.6" "special case"]
theorem exists_isOpenImmersion_isProjectiveMorphism_of_isAffine_toSpec {R : CommRingCat.{u}}
    {W : Scheme.{u}} [IsAffine W] (g : W ⟶ Spec R) [LocallyOfFiniteType g] :
    ∃ (Y : Scheme.{u}) (j : W ⟶ Y) (p : Y ⟶ Spec R),
      IsOpenImmersion j ∧ IsProjectiveMorphism p ∧ j ≫ p = g :=
  exists_isOpenImmersion_isProjectiveMorphism_of_isHQuasiProjective
    (isHQuasiProjective_of_isAffine_toSpec g)

end AlgebraicGeometry

end
