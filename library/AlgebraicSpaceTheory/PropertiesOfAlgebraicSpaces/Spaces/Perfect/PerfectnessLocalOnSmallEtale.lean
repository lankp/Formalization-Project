/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PerfectnessLocalOnSmallEtale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFinitenessEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.CohomologyOnSites.Perfect.LocalNatureAnySite
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteKernel
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SitesAndSheaves.GlobalSections
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Perfectness is local on the small étale site

## Main results

* `AlgebraicGeometry.Space.isPerfect_of_locally`: an object of the derived category of modules on an
  algebraic space is perfect if it is perfect locally on the small étale site.

## Implementation notes

The hypothesis is stated on the localized ringed sites, whose instances are local here.

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08G6](https://stacks.math.columbia.edu/tag/08G6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u d

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

variable [HasDerivedCategory.{d} (SheafOfModules.{u}
  (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))]
variable [∀ U : (smallEtaleRingedSite B S hS F hF).C, HasDerivedCategory.{d}
  (SheafOfModules.{u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).over U))]

attribute [local instance] RingedSite.iterHasSheafifyAll RingedSite.iterWEqAll
  RingedSite.sliceRestrictionPreservesFiniteLimits
  RingedSite.sliceRestrictionPreservesFiniteColimits
  RingedSite.locallyOverRingSheafHasDerivedCategory RingedSite.ovHasDerived

/-- An object `E` of `D(𝒪_F)` is perfect if every object `U` of the small étale site of `F` has a
covering `{V ⟶ U}` such that the restriction of `E` to each `V` is perfect. -/
theorem isPerfect_of_locally
    (E : DerivedCategory (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)))
    (h : ∀ U : (smallEtaleRingedSite B S hS F hF).C,
      ∃ P : Presieve U, Sieve.generate P ∈ (smallEtaleRingedSite B S hS F hF).J U ∧
        ∀ ⦃V : (smallEtaleRingedSite B S hS F hF).C⦄ (f : V ⟶ U), P f →
          ((smallEtaleRingedSite B S hS F hF).over V).IsPerfect
            ((SheafOfModules.overFunctor.{u}
              (DCAG.SheafOfModules.Tensor.ringSheaf
                (smallEtaleRingedSite B S hS F hF).O) V).mapDerivedCategory.obj E)) :
    (smallEtaleRingedSite B S hS F hF).IsPerfect E :=
  RingedSite.isPerfect_of_locally_anySite (smallEtaleRingedSite B S hS F hF) E h

end AlgebraicGeometry.Space
