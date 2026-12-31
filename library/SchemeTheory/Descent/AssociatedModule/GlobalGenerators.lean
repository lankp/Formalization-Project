/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/GlobalGenerators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import SchemeTheory.Descent.AssociatedModule.EssentialImage
public import SchemeTheory.Descent.AssociatedModule.FullOnFree
public import SchemeTheory.Descent.AssociatedModule.FullyFaithful
public import SchemeTheory.Descent.AssociatedModule.Functor
public import SchemeTheory.Descent.AssociatedModule.OpenRestriction
public import SchemeTheory.Descent.AssociatedModule.PresheafPullback
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.RingedSite
public import SchemeTheory.Descent.AssociatedModule.UnitFree
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.Stacks.Quasicoherent.Descent.AssociatedModuleColimits
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fppf.SieveToFamily
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor

/-!
# Global sections on a site with a final object

A global section of a sheaf of modules is a compatible family of sections. If the site has a final
object, the family is determined by its member there, so the global sections form a small type.

## Main results

* `SheafOfModules.small_sections_of_isTerminal`: global sections form a small type if the site has a
  final object.

## References

* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe r v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- If the site has a final object, then the global sections of a sheaf of modules form a small
type. -/
theorem small_sections_of_isTerminal {T : C} (hT : IsTerminal T)
    (M : SheafOfModules.{r} R) : Small.{r} M.sections := by
  refine small_of_injective (f := fun s : M.sections ↦ s.val (op T)) ?_
  intro s t hst
  refine Subtype.ext (funext fun X ↦ ?_)
  rw [← s.property (f := (hT.from X.unop).op), ← t.property (f := (hT.from X.unop).op)]
  exact congrArg _ hst

end SheafOfModules

end
