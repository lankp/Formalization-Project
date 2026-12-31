/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineOpensQuasiCoherentReflection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineOpensSite
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
public import Preliminaries.CohomologyOnSites.Cech.FirstVanishingAndSections
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
public import Preliminaries.CohomologyOnSites.Cech.VanishingOnCofinalCoverings
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.CoconeOfRingCocone
public import Preliminaries.CommutativeAlgebra.CohomologyPresheaf.SiteSectionsComparison
public import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import Preliminaries.SimplicialMethods.ConstantCofaceMapComplex
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import SchemeTheory.CohomologyOfSchemes.ProperLimitStage.NoetherianChow
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux1
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux4
public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.Descent.AssociatedModule.EssentialImage
public import SchemeTheory.Descent.AssociatedModule.FullOnFree
public import SchemeTheory.Descent.AssociatedModule.FullyFaithful
public import SchemeTheory.Descent.AssociatedModule.Functor
public import SchemeTheory.Descent.AssociatedModule.PresheafPullback
public import SchemeTheory.Descent.AssociatedModule.UnitFree
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.Descent.QuasiCoherentSectionsModule
public import SchemeTheory.Descent.SectionsPullbackComparison.GeneratingFamily
public import SchemeTheory.Descent.Stacks.Quasicoherent.Descent.AssociatedModuleColimits
public import SchemeTheory.EtaleCohomology.Descent.Module.AmitsurAcyclic
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.LimitsOfSchemes.AffineNoetherianApproximation
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.MapToFiniteType
public import SchemeTheory.LimitsOfSchemes.General.Approximation
public import SchemeTheory.LimitsOfSchemes.GenericPoints
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.LimitsOfSchemes.ProperFinitePresentationLimit
public import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
public import SchemeTheory.MoreOnFlatness.SubschemeLimitQcqs
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.Dominant.GenericPoints
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.ProperComplementExtension
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.FiniteSet
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import SchemeTheory.Schemes.Valuative.Specialization
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites
public import SchemeTheory.TopologiesOnSchemes.Fppf.SieveToFamily
public import SchemeTheory.TopologiesOnSchemes.Ph.ProperImmersion
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentDenseSubsiteReflection
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct
public import SchemeTheory.TopologiesOnSchemes.StandardCoveringSingletonReduction
public import SchemeTheory.TopologiesOnSchemes.Vtopology.CoveringExistence

/-!
# Quasi-coherence of `𝒪_X`-modules is detected on the affine opens

The affine opens of a scheme `X` form a dense subsite of the site of all opens. Therefore
restriction to the affine opens is an equivalence of categories of modules, and an `𝒪_X`-module is
quasi-coherent if and only if its restriction to the affine opens is.

## Main definitions

* `AlgebraicGeometry.Scheme.affineOpensModuleRestriction`: restriction of sheaves of
  `𝒪_X`-modules along `Scheme.affineOpensToOpens`, over the structure sheaf of
  `AlgebraicGeometry.Scheme.affineZariskiRingedSite`.
* `AlgebraicGeometry.Scheme.affineOpensModuleRestrictionEquivalence`: restriction of sheaves of
  modules to the affine opens is an equivalence of categories.

## Main results

* `AlgebraicGeometry.Scheme.isQuasicoherentOnSite_of_affineOpensModuleRestriction`:
  reflection of quasi-coherence across the affine opens of a scheme — a sheaf of
  `𝒪_X`-modules whose restriction to the affine opens is quasi-coherent on the affine site is
  quasi-coherent on `X.Opens`.
* `AlgebraicGeometry.Scheme.isQuasicoherentOnSite_affineOpensModuleRestriction`: the
  preservation direction, from
  `DCAG.SheafOfModules.isQuasicoherentOnSite_restriction`.
* `AlgebraicGeometry.Scheme.isQuasicoherentOnSite_affineOpensModuleRestriction_iff`: the two
  together, as an `iff`.

## References

* [Stacks, Tag 0GZZ](https://stacks.math.columbia.edu/tag/0GZZ)
* [Stacks, Tag 0GZX](https://stacks.math.columbia.edu/tag/0GZX)
* [Stacks, Tag 03DM](https://stacks.math.columbia.edu/tag/03DM)
* [Stacks, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-- Restriction of sheaves of `𝒪_X`-modules to the affine opens of `X`, over the structure
sheaf of `AlgebraicGeometry.Scheme.affineZariskiRingedSite`. -/
abbrev Scheme.affineOpensModuleRestriction :
    SheafOfModules.{u} X.ringCatSheaf ⥤
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O) :=
  DCAG.DenseSubsiteModules.moduleRestrictionOfUniv.{u, u} X.affineOpensTopology
    X.affineOpensToOpens X.ringCatSheaf

/-- Restriction of sheaves of modules to the affine opens of a scheme is an equivalence of
categories. The affine opens are a dense subsite of `X.Opens`, so
`DCAG.DenseSubsiteModules.moduleRestrictionEquivalenceOfUniv` applies; both of its module
universes are `u`. -/
def Scheme.affineOpensModuleRestrictionEquivalence :
    SheafOfModules.{u} X.ringCatSheaf ≌
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O) :=
  DCAG.DenseSubsiteModules.moduleRestrictionEquivalenceOfUniv.{u, u} X.affineOpensTopology
    X.affineOpensToOpens X.ringCatSheaf

/-- Reflection of quasi-coherence across the affine opens of a scheme. A sheaf of
`𝒪_X`-modules on the site `X.Opens` of all opens of `X` whose restriction to the affine opens is
quasi-coherent on the ringed site `(X_{affine, Zar}, 𝒪)` is quasi-coherent on `X.Opens`. -/
theorem Scheme.isQuasicoherentOnSite_of_affineOpensModuleRestriction
    (M : SheafOfModules.{u} X.ringCatSheaf)
    (h : ((X.affineOpensModuleRestriction).obj M).IsQuasicoherentOnSite) :
    M.IsQuasicoherentOnSite :=
  DCAG.SheafOfModules.isQuasicoherentOnSite_of_subsiteRestriction.{u, u, u, u}
    X.affineOpensTopology X.affineOpensToOpens X.ringCatSheaf M h

/-- Preservation of quasi-coherence by restriction to the affine opens of a scheme. The
restriction to the affine opens of a quasi-coherent sheaf of `𝒪_X`-modules is quasi-coherent on
the ringed site `(X_{affine, Zar}, 𝒪)`. -/
theorem Scheme.isQuasicoherentOnSite_affineOpensModuleRestriction
    (M : SheafOfModules.{u} X.ringCatSheaf) (hM : M.IsQuasicoherentOnSite) :
    ((X.affineOpensModuleRestriction).obj M).IsQuasicoherentOnSite :=
  ((DCAG.SheafOfModules.isQuasicoherentOnSite_subsiteRestriction_iff.{u, u, u, u}
    X.affineOpensTopology X.affineOpensToOpens X.ringCatSheaf M).mpr hM)

/-- Quasi-coherence of a sheaf of `𝒪_X`-modules is detected on the affine opens of `X`. The
restriction of a sheaf of `𝒪_X`-modules to the affine opens, over the restricted structure
sheaf, is quasi-coherent on the ringed site `(X_{affine, Zar}, 𝒪)` if and only if the module
itself is quasi-coherent on `X.Opens`. -/
theorem Scheme.isQuasicoherentOnSite_affineOpensModuleRestriction_iff
    (M : SheafOfModules.{u} X.ringCatSheaf) :
    ((X.affineOpensModuleRestriction).obj M).IsQuasicoherentOnSite ↔
      M.IsQuasicoherentOnSite :=
  DCAG.SheafOfModules.isQuasicoherentOnSite_subsiteRestriction_iff.{u, u, u, u}
    X.affineOpensTopology X.affineOpensToOpens X.ringCatSheaf M

end AlgebraicGeometry
