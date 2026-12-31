/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartwiseDerivedIsomorphismDetection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ClosedSubspaceStructureSheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DefiningIdealEtaleRestriction
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ModulesOnSpaces
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfectCanonical
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.InverseImageRingedSiteInstances
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Perfect.ProperClosedSubset
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.DerivedPullbackData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartwiseIsomorphismDetection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleUnitCompJoin
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Spaces.SmallEtaleFlatTopos
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.SitesAndSheaves.Sheaf.HasSheafComposeForgetRing
public import SchemeTheory.CohomologyOfSchemes.FlatModuleCohomologyBaseChange.DerivedLocality
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# The derived category of modules in statements on étale charts

## Main definitions

* `AlgebraicGeometry.Space.chartwiseLocalityHasDerivedCategory`: the derived category of the
  `𝒪`-modules of an algebraic space.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] enoughInjectives_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The standard derived category of the `𝒪`-modules of an algebraic space. -/
@[instance_reducible] alias chartwiseLocalityHasDerivedCategory := instModulesHasDerivedCategory

attribute [local instance] chartwiseLocalityHasDerivedCategory

/-- Additivity of the inverse image of `𝒪`-modules along the structure morphism of an étale
chart. -/
local instance chartwiseLocalityAdditiveModulePullback (Y : AlgebraicSpaces B S hS)
    (V : SmallEtale B S hS Y.obj) :
    (modulePullback B S hS (chartToSpace B S hS Y V)).Additive :=
  DCAG.Sheaves.DerivedPullback.pullbackModules_additive
    (X := smallEtaleRingedTopos B S hS (chartSpace B S hS Y V))
    (Y := smallEtaleRingedTopos B S hS Y) _

end AlgebraicGeometry.Space
