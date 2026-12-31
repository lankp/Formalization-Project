/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ReflexiveOpenEquivalence/RestrictStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.FiberRank.GenericPoint
public import SchemeTheory.PropertiesOfSchemes.NoetherianClosedPoints
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.ReflexiveHull.DualStalk
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.CohomologyOfSchemes.CoherentAbelian.HigherDirectImage
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOfModules.ReflexiveHull.LocalKernelPresentation
public import Preliminaries.SheavesOfModules.InternalHomLocalKernel.Basic
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.ModulesOnSites.Presheaf.SheafInternalHomFirstVariable
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen

/-!
# The restriction of a coherent module along an open immersion

Let `j : W ⟶ X` be an open immersion into a locally Noetherian scheme and `F` a coherent
`𝒪_X`-module. The restriction `F|_W` is coherent.

## Main results

* `isCoherent_restrict_of_isOpenImmersion`: the restriction of a coherent module on a locally
  Noetherian scheme along an open immersion is coherent

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveModules

variable {X W : Scheme.{u}}

/-- The restriction of a coherent module on a locally Noetherian scheme along an open immersion is
coherent. -/
public theorem isCoherent_restrict_of_isOpenImmersion (j : W ⟶ X) [IsOpenImmersion j]
    [IsLocallyNoetherian X] (F : X.Modules) (hFcoh : F.IsCoherent) :
    (F.restrict j).IsCoherent :=
  let : IsLocallyNoetherian W := isLocallyNoetherian_of_isOpenImmersion j
  let := hFcoh
  let := AlgebraicGeometry.isCoherent_pullback j F
  DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := W.ringCatSheaf)
    ((Scheme.Modules.restrictFunctorIsoPullback j).app F)

end DCAG.AlgebraicGeometry.ReflexiveModules

end
