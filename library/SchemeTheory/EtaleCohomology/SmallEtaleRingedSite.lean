/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleRingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.Pullback
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Defs
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.StrictlyHenselianFiniteAlgebras
public import Preliminaries.SetTheory.Affine
public import Preliminaries.SetTheory.EssentiallySmallSchemes
public import Preliminaries.SitesAndSheaves.Density
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.EtaleCohomology.ClosedImmersionsPushforward.LiftingMorphisms
public import SchemeTheory.EtaleCohomology.EnoughGeometricPoints
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselization
public import SchemeTheory.EtaleCohomology.Topologies.Etale.RepresentableSheaves
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.Comparison
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.EtaleCohomology.Topologies.FpqcSmallEtaleSheaf
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.DescentFullyFaithful
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections
public import SchemeTheory.MorphismsOfSchemes.Affine.Artinian
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic
public import SchemeTheory.Schemes.Points.FieldValued
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiLimits
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Etale.JointlySurjectiveSieves
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallAffineSite
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSiteOver
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheaf
import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf

/-!
# The small étale ringed site of a scheme

## Main definitions

* `AlgebraicGeometry.SmallEtale.commRingStructureSheaf`: the étale structure sheaf.
* `AlgebraicGeometry.smallEtaleRingedSite`: the small étale ringed site.

## References

* [Stacks Project, Tag 04HZ](https://stacks.math.columbia.edu/tag/04HZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The presheaf of commutative rings `U ↦ Γ(U, 𝒪_U)` on the small étale site. -/
abbrev SmallEtale.commRingStructurePresheaf :
    (SmallEtale B S hS)ᵒᵖ ⥤ CommRingCat.{u} :=
  (SmallEtale.toScheme B S hS).op ⋙ Scheme.Γ

/-- The presheaf of rings `U ↦ Γ(U, 𝒪_U)` is an étale sheaf. -/
theorem SmallEtale.commRingStructure_isSheaf :
    Presheaf.IsSheaf (SmallEtale.topology B S hS)
      (SmallEtale.commRingStructurePresheaf B S hS) :=
  DCAG.Sites.isSheaf_commRingCat_of_isSheaf_forget _ _
    (SmallEtale.isSheaf_globalSections B S hS)

/-- The étale structure sheaf, as a sheaf of commutative rings. -/
def SmallEtale.commRingStructureSheaf :
    Sheaf (SmallEtale.topology B S hS) CommRingCat.{u} :=
  ⟨SmallEtale.commRingStructurePresheaf B S hS, SmallEtale.commRingStructure_isSheaf B S hS⟩

/-- The presheaf of the étale structure sheaf is `U ↦ Γ(U, 𝒪_U)`. -/
@[simp]
theorem SmallEtale.commRingStructureSheaf_obj :
    (SmallEtale.commRingStructureSheaf B S hS).obj =
      SmallEtale.commRingStructurePresheaf B S hS :=
  rfl

/-- The small étale site of a scheme with its structure sheaf, as a ringed site. -/
abbrev smallEtaleRingedSite : RingedSite.{u + 1, u, u} where
  C := SmallEtale B S hS
  J := SmallEtale.topology B S hS
  O := SmallEtale.commRingStructureSheaf B S hS

end AlgebraicGeometry
