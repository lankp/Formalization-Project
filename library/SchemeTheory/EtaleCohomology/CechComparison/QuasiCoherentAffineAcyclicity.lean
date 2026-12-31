/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/CechComparison/QuasiCoherentAffineAcyclicity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.Cech.VanishingAlongAFunctor
public import Preliminaries.CohomologyOnSites.DerivedSections.RightDerivedSectionsEssentiallySmall
public import Preliminaries.CommutativeAlgebra.CohomologyPresheaf.SiteSectionsComparison
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import SchemeTheory.Descent.Topologies.CechVanishingStandardCovering
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import SchemeTheory.EtaleCohomology.CechComparison.AssociatedModuleOnCoarserTopologies
public import SchemeTheory.EtaleCohomology.CechComparison.AssociatedModuleOnTheSmallEtaleSite
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleEtaleSheafPullback
public import SchemeTheory.TopologiesOnSchemes.BigSites.Basic
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleStandardCoverings

/-!
# The fpqc sheaf of abelian groups of a quasi-coherent module

## Main definitions

* `AlgebraicGeometry.fpqcOverAssociatedSheaf`: the fpqc sheaf `(f : T ⟶ S) ↦ Γ(T, f^*F)` of a
  quasi-coherent `𝒪_S`-module `F`.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent]

/-- The fpqc sheaf of abelian groups `(f : T ⟶ S) ↦ Γ(T, f^*F)` on the category of `S`-schemes. -/
def fpqcOverAssociatedSheaf : Sheaf (Scheme.fpqcTopology.{u}.over S) AddCommGrpCat.{u} :=
  ⟨quasiCoherentPresheafFunctor S F,
    DCAG.EtaleCohomology.isSheaf_associatedPresheaf_of_le S F le_rfl⟩

end AlgebraicGeometry
