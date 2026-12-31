/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualizingUniqueness/Model.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Sites.GlobalSections.ModuleCohomologyFilteredColimits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomologyFilteredColimits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCohomologyFilteredColimits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelFinitePresentation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModuleCohomologyFilteredColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkDerivedTensorTransport
public import Preliminaries.CohomologyOnSites.FilteredColimits.CohomologyOverAnObject
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorMonoidalClosed
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjectsTFAE
public import Preliminaries.ModulesOnSites.DenseSubsiteRingedSite
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.AffineTensor

/-!
# The equi-universe model of the small étale site is locally ringed

## Main results

* `AlgebraicGeometry.Space.smallEtaleModelRingedSite_isLocallyRinged`: the equi-universe model of
  the small étale ringed site of an algebraic space is a locally ringed site.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The equi-universe model of the small étale ringed site of an algebraic space is a locally ringed
site (compare Stacks 04KH). -/
theorem smallEtaleModelRingedSite_isLocallyRinged :
    RingedSite.IsLocallyRinged (smallEtaleModelRingedSite B S hS F hF) :=
  have : (smallEtaleModelEquivalence B S hS F).functor.IsDenseSubsite
      (smallEtaleModelTopology B S hS F) (smallEtaleRingedSite B S hS F hF).J :=
    smallEtaleModelEquivalence_functor_isDenseSubsite B S hS F
  RingedSite.isLocallyRinged_denseRestrict (smallEtaleModelTopology B S hS F)
    (smallEtaleRingedSite B S hS F hF) (smallEtaleModelEquivalence B S hS F).functor
    (smallEtaleRingedSite_isLocallyRinged B S hS F hF)

end AlgebraicGeometry.Space
