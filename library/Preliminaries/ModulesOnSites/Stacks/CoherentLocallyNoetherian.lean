/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/CoherentLocallyNoetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
public import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.Categories.Limits.PullbackChartPasting
public import Preliminaries.Categories.Limits.VanKampenCoproducts
public import Preliminaries.ModulesOnSites.CartesianLocalOnCover
public import Preliminaries.ModulesOnSites.CartesianSheafCondition
public import Preliminaries.ModulesOnSites.MixedUniverseTensor
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomVariance
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentLocality
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import Preliminaries.SitesAndSheaves.UliftYonedaCoproduct
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels

/-!
# Isomorphisms and finite presentation of modules on a site

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w m t

namespace SheafOfModules

section SingleSite

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- A module that is isomorphic to one with a finite global presentation has one. -/
theorem HasFiniteGlobalPresentation.of_iso {M N : SheafOfModules.{m} R} (e : M ≅ N)
    (h : HasFiniteGlobalPresentation M) : HasFiniteGlobalPresentation N := by
  obtain ⟨n, k, P, Q, ι, κ, hP, hQ, a, b, hab, ⟨hb⟩⟩ := h
  refine ⟨n, k, P, Q, ι, κ, hP, hQ, a, b ≫ (uliftForPresentationMapIso e).hom, ?_, ⟨?_⟩⟩
  · rw [← Category.assoc, hab, zero_comp]
  · exact hb.ofIsoColimit (Cofork.ext (uliftForPresentationMapIso e) rfl)

/-- A module that is isomorphic to a finitely presented one is finitely presented. -/
theorem IsFinitePresentationOnSite.of_iso {M N : SheafOfModules.{m} R} (e : M ≅ N)
    (h : M.IsFinitePresentationOnSite) : N.IsFinitePresentationOnSite where
  locally_hasFiniteGlobalPresentation U := by
    obtain ⟨I, V, f, hcover, hpres⟩ := h.locally_hasFiniteGlobalPresentation U
    exact ⟨I, V, f, hcover,
      fun i ↦ .of_iso ((SheafOfModules.overFunctor R (V i)).mapIso e) (hpres i)⟩

end SingleSite

end SheafOfModules
