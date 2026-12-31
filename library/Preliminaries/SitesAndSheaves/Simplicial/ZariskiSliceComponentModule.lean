/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Simplicial/ZariskiSliceComponentModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdditivityOfDirectAndInverseImage
public import Preliminaries.Categories.Functor.Bifunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentDenseSubsite
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.AffineOpenHom
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.RingUniverseLift
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.AssociatedModule.RingedSite
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.PresheafPullback
public import SchemeTheory.Descent.AssociatedModule.OpenRestriction
public import SchemeTheory.Descent.AssociatedModule.Functor
public import SchemeTheory.Descent.AssociatedModule.EssentialImage
public import Preliminaries.Topology.Simplicial.SliceSite
public import Preliminaries.SitesAndSheaves.SlicePost.Pushforward
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModules
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentLocality
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackGlobalPresentation
public import Preliminaries.ModulesOnSites.LocallyRingedSites.MorphismsGeneral
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors

/-!
# Sheafification on the opens in an open of a scheme

The site of the opens contained in an open `V` of a scheme is essentially small, so that abelian
presheaves on it have sheafifications.

## Main results

* `AlgebraicGeometry.SimplicialScheme.opensOver_hasSheafify`: sheafifications exist.
* `AlgebraicGeometry.SimplicialScheme.opensOver_wEqualsLocallyBijective`: the morphisms that
  sheafification makes isomorphisms are the locally bijective ones.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.SimplicialScheme

/-- The category of the opens contained in an open `V` of a scheme is essentially small. -/
instance essentiallySmall_over_opens (S : Scheme.{u}) (V : Opens S) :
    EssentiallySmall.{u} (Over V) :=
  essentiallySmall_of_small_of_locallySmall (Over V)

/-- Abelian presheaves on the opens contained in an open `V` of a scheme have sheafifications. -/
instance opensOver_hasSheafify (S : Scheme.{u}) (V : Opens S) :
    HasSheafify ((Opens.grothendieckTopology ↥S).over V) AddCommGrpCat.{u} := by
  let : CategoryTheory.Limits.PreservesLimits (forget AddCommGrpCat.{u}) :=
    AddCommGrpCat.forget_preservesLimits
  exact hasSheafifyEssentiallySmallSite ((Opens.grothendieckTopology ↥S).over V)
    AddCommGrpCat.{u}

/-- A morphism of abelian presheaves on the opens contained in an open `V` of a scheme becomes an
isomorphism after sheafification if and only if it is locally bijective. -/
instance opensOver_wEqualsLocallyBijective (S : Scheme.{u}) (V : Opens S) :
    ((Opens.grothendieckTopology ↥S).over V).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  let : CategoryTheory.Limits.PreservesLimits (forget AddCommGrpCat.{u}) :=
    AddCommGrpCat.forget_preservesLimits
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall
    (A := AddCommGrpCat.{u}) ((Opens.grothendieckTopology ↥S).over V)

end AlgebraicGeometry.SimplicialScheme
