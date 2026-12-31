/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AdicFiniteAlgebraization/
ClosedImmersionBaseChangeIdentification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import SchemeTheory.Divisors.NormInvertible.Recognition
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.RingedToposHom
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
public import SchemeTheory.EtaleCohomology.RecoveringMorphisms.RingedSiteHom
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionIdealCorrespondence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafPushforwardDictionary
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.KernelIdealSheafIsoInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartBaseChangeEtaleSquareComparison
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSectionGenerators
public import Preliminaries.ModulesOnSites.Sheaf.PullbackModuleNatIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian

/-!
# Factorization through a closed immersion

## Main results

* `AlgebraicGeometry.Space.exists_comp_eq_of_kernelIdealSheaf_le`: a morphism factors through a
  closed immersion if its kernel ideal sheaf contains that of the immersion.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism factors through a closed immersion if its kernel ideal sheaf contains that of the
immersion. -/
theorem exists_comp_eq_of_kernelIdealSheaf_le {T Z X : AlgebraicSpaces B S hS} (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (h : T ⟶ X)
    (hle : kernelIdealSheaf B S hS i ≤ kernelIdealSheaf B S hS h) :
    ∃ g : T ⟶ Z, g ≫ i = h := by
  have : Mono i.hom := mono_of_isClosedImmersion B S hS i.hom hi
  let W : ClosedSubspaces B S hS X.1 :=
    ⟨Subfunctor.range i.hom, isClosedSubspace_range_of_isClosedImmersion B S hS i.hom Z.2 hi⟩
  let e : Z ≅ (⟨W.1.toFunctor, W.2.1⟩ : AlgebraicSpaces B S hS) :=
    (ObjectProperty.fullyFaithfulι _).preimageIso (asIso (Subfunctor.toRange i.hom))
  have he : e.hom ≫ (ObjectProperty.homMk W.1.ι :
      (⟨W.1.toFunctor, W.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X) = i :=
    ObjectProperty.hom_ext _ (Subfunctor.toRange_ι i.hom)
  have hk : kernelIdealSheaf B S hS i = definingIdealSheaf B S hS X W :=
    (congrArg _ he.symm).trans (kernelIdealSheaf_comp_of_isIso B S hS _ _)
  obtain ⟨g, hg⟩ :=
    (exists_comp_eq_iff_definingIdealSheaf_le_kernelIdealSheaf B S hS X W h).2 (hk ▸ hle)
  exact ⟨g ≫ e.inv, by rw [Category.assoc, ← he, e.inv_hom_id_assoc]; exact hg⟩

end AlgebraicGeometry.Space

end
