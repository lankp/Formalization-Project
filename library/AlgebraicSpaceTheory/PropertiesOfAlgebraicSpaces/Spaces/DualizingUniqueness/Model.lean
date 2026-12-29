/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualizingUniqueness/Model.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualizingComplexEtaleCharts
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DerivedDuality.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelFinitePresentation
public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjectsTFAE
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomRestriction
public import Preliminaries.ModulesOnSites.DenseSubsiteRingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged

/-!
# The derived category of an algebraic space on the equi-universe model of its small étale site
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- **Stacks 04KH on the equi-universe model**: the model of the small étale ringed site of an
algebraic space is a locally ringed site, being the restriction of a locally ringed site to a
dense subsite. -/
theorem smallEtaleModelRingedSite_isLocallyRinged :
    RingedSite.IsLocallyRinged (smallEtaleModelRingedSite B S hS F hF) :=
  have : (smallEtaleModelEquivalence B S hS F).functor.IsDenseSubsite
      (smallEtaleModelTopology B S hS F) (smallEtaleRingedSite B S hS F hF).J :=
    smallEtaleModelEquivalence_functor_isDenseSubsite B S hS F
  RingedSite.isLocallyRinged_denseRestrict (smallEtaleModelTopology B S hS F)
    (smallEtaleRingedSite B S hS F hF) (smallEtaleModelEquivalence B S hS F).functor
    (smallEtaleRingedSite_isLocallyRinged B S hS F hF)

end AlgebraicGeometry.Space
