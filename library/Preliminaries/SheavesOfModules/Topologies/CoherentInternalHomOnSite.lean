/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/CoherentInternalHomOnSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.FreeSectionsTuples
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.ModulesOnSites.Sheaf.UniverseLift
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Coherence on a site under a change of universe

## Main results

* `DCAG.SheafOfModules.isCoherentOnSite_of_moduleULift`: a sheaf of modules that is coherent in a
  larger universe is coherent.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w m t

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A sheaf of modules whose sections are isomorphic, compatibly with restriction, to those of a
coherent one is coherent. -/
private theorem isCoherentOnSite_of_sectionwiseAddEquiv {M : _root_.SheafOfModules.{m} R}
    {N : _root_.SheafOfModules.{t} R} (e : ∀ U, M.val.obj U ≃+ N.val.obj U)
    (he : ∀ U (a : R.obj.obj U) (x : M.val.obj U), e U (a • x) = a • e U x)
    (hn : ∀ {V W} (f : V ⟶ W) (x : M.val.obj V),
      e W (M.val.restrictₛₗ f x) = N.val.restrictₛₗ f (e V x))
    (h : _root_.SheafOfModules.IsCoherentOnSite M) : _root_.SheafOfModules.IsCoherentOnSite N := by
  refine .mk' ?_ fun U n s ↦ ?_
  · exact isFiniteType_of_sectionwiseEquiv (fun _ ↦ RingEquiv.refl _) e he hn h.isFiniteType
  · exact CoherentLift.relations_isFiniteType_of_sectionwiseEquiv (fun _ ↦ RingEquiv.refl _)
      (fun _ _ ↦ rfl) e he hn s (h.kernel_isFiniteType U n _)

/-- A sheaf of modules that is coherent in a larger universe is coherent. -/
theorem isCoherentOnSite_of_moduleULift {A : _root_.SheafOfModules.{m} R}
    (h : _root_.SheafOfModules.IsCoherentOnSite ((moduleULift.{t} R).obj A)) :
    _root_.SheafOfModules.IsCoherentOnSite A :=
  isCoherentOnSite_of_sectionwiseAddEquiv (fun _ ↦ AddEquiv.ulift)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) h

end DCAG.SheafOfModules

end
