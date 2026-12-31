/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/UFDExtensionInvertibleGlobal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.Basic
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.Divisors.InvertibleSheafPullback
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.EffectiveCartier.StalkwiseRegular
public import SchemeTheory.Descent.ZariskiModuleChartComparison
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SitesAndSheaves.Descent.SingletonCoalgebraObj
public import Preliminaries.Stacks.Sites.Descent.OfRefinement
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.CoherentAbelian.HigherDirectImage
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.LimitsOfSchemes.LocalSchemesFpqcCover.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput

/-!
# Invertible modules and finite locally free modules of rank one

On a scheme, a sheaf of modules is invertible if and only if it is finite locally free of rank one.
Hence invertibility is invariant under isomorphism.

## Main results

* `DCAG.UFDExtensionGlobal.isInvertible_iff_isFiniteLocallyFreeOfRank_one`: invertibility of a sheaf
  of modules on a scheme is finite local freeness of rank one, in the pointwise form of that
  predicate
* `DCAG.UFDExtensionGlobal.isInvertible_of_iso`: invertibility depends only on the isomorphism class
  of a sheaf of modules

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.UFDExtensionGlobal

/-- Invertibility of a sheaf of modules on a scheme is finite local freeness of rank one, in the
pointwise form of that predicate. -/
theorem isInvertible_iff_isFiniteLocallyFreeOfRank_one {X : Scheme.{u}} (M : X.Modules) :
    DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M ↔
      Scheme.Modules.IsFiniteLocallyFreeOfRank M 1 :=
  (DCAG.ModuleDescent.isInvertible_iff_isFiniteLocallyFreeOfRank_one X M).trans
    (Scheme.Modules.isFiniteLocallyFreeOfRank_iff M 1).symm

/-- Invertibility depends only on the isomorphism class of a sheaf of modules. -/
theorem isInvertible_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (h : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M) :
    DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N :=
  (isInvertible_iff_isFiniteLocallyFreeOfRank_one N).2
    (Scheme.Modules.IsFiniteLocallyFreeOfRank.of_iso e
      ((isInvertible_iff_isFiniteLocallyFreeOfRank_one M).1 h))

end DCAG.UFDExtensionGlobal

end
