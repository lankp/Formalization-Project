/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleEnoughAffineObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.SitesAndSheaves.WeaklyContractible
public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.Descent.AssociatedModule.EssentialImage
public import SchemeTheory.Descent.AssociatedModule.FullOnFree
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFullyFaithful
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites

/-!
# The small étale site has enough affine objects
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Every object of the small étale site has a covering by affine objects. -/
theorem SmallEtale.hasEnoughObjects_isAffine :
    (SmallEtale.topology B S hS).HasEnoughObjects (SmallEtale.IsAffine B S hS) := by
  intro T
  refine ⟨_,
    ((SmallEtale.affineSubordinateCover B S hS T).reindex Equiv.ulift.symm).X,
    ((SmallEtale.affineSubordinateCover B S hS T).reindex Equiv.ulift.symm).f, ?_,
    fun i ↦ i.1.2⟩
  rw [show Sieve.ofArrows _ _ = (SmallEtale.affineSubordinateCover B S hS T).sieve₀ from
    congrArg Sieve.generate
      ((SmallEtale.affineSubordinateCover B S hS T).presieve₀_reindex Equiv.ulift.symm)]
  exact SmallEtale.mem_topology_sieve₀_affineSubordinateCover B S hS T

end AlgebraicGeometry
