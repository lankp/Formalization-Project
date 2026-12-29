/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleRingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Henselian
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselization
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.StrictlyHenselianFiniteAlgebras
public import Preliminaries.MoreOnAlgebra.Variety.CompleteLocal.StrictlyHenselian
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.RingTheory.Unramified.Finite
public import Mathlib.CategoryTheory.CofilteredSystem
public import SchemeTheory.EtaleCohomology.Etale.SupportSections
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.DescentFullyFaithful
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections
public import SchemeTheory.EtaleCohomology.ClosedImmersionsPushforward.LiftingMorphisms
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Topology.LocallyClosed
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.CategoryTheory.Filtered.FinallySmall
public import SchemeTheory.EtaleCohomology.EnoughGeometricPoints
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Sheafify
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.Comparison
public import SchemeTheory.MorphismsOfSchemes.Affine.Artinian
public import SchemeTheory.TopologiesOnSchemes.Etale.JointlySurjectiveSieves
public import Mathlib.CategoryTheory.Limits.Types.Coequalizers
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Preliminaries.SitesAndSheaves.Density
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import SchemeTheory.TopologiesOnSchemes.EtaleCohomology.PointsOtherTopologies.SmallEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Defs
public import Preliminaries.SitesAndSheaves.Point.ConservativeFamily

/-!
# The small étale ringed site of a scheme

Let `B` be a big étale site containing a scheme `S`. The small étale site of `S`, together with
the sheaf of global functions `T ↦ Γ(T, 𝒪_T)`, is a ringed site, and it is *locally* ringed: the
sections `0` and `1` of the structure sheaf are nowhere equal, and every section is, on some
étale covering, either a unit or has unit complement.

## Main definitions

* `AlgebraicGeometry.SmallEtale.commRingStructureSheaf` — the structure sheaf of the small étale
  site of `S`, with values in commutative rings.
* `AlgebraicGeometry.smallEtaleRingedSite` — the small étale site of `S` with that structure
  sheaf, as a ringed site.

## References

* [Stacks Project, Tag 04HZ](https://stacks.math.columbia.edu/tag/04HZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The structure sheaf of commutative rings -/

/-- The presheaf of commutative rings of global functions on the small étale site of `S`. -/
public abbrev SmallEtale.commRingStructurePresheaf :
    (SmallEtale B S hS)ᵒᵖ ⥤ CommRingCat.{u} :=
  (SmallEtale.toScheme B S hS).op ⋙ Scheme.Γ

/-- Global functions form a sheaf of commutative rings on the small étale site of `S`. -/
public theorem SmallEtale.commRingStructure_isSheaf :
    Presheaf.IsSheaf (SmallEtale.topology B S hS)
      (SmallEtale.commRingStructurePresheaf B S hS) :=
  DCAG.Sites.isSheaf_commRingCat_of_isSheaf_forget _ _
    (SmallEtale.isSheaf_globalSections B S hS)

/-- The structure sheaf of commutative rings of the small étale site of `S`. -/
public def SmallEtale.commRingStructureSheaf :
    Sheaf (SmallEtale.topology B S hS) CommRingCat.{u} :=
  ⟨SmallEtale.commRingStructurePresheaf B S hS, SmallEtale.commRingStructure_isSheaf B S hS⟩

/-- The structure sheaf of commutative rings has the presheaf of global functions as its
underlying presheaf. -/
@[simp]
public theorem SmallEtale.commRingStructureSheaf_obj :
    (SmallEtale.commRingStructureSheaf B S hS).obj =
      SmallEtale.commRingStructurePresheaf B S hS :=
  rfl

/-- The small étale site of `S`, endowed with its structure sheaf of commutative rings, as a
ringed site. -/
public abbrev smallEtaleRingedSite : RingedSite.{u + 1, u, u} where
  C := SmallEtale B S hS
  J := SmallEtale.topology B S hS
  O := SmallEtale.commRingStructureSheaf B S hS

end AlgebraicGeometry

end
