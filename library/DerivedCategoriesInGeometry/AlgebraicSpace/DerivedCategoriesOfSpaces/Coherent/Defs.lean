/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentAbelian
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSheavesAbelian
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.CoherentDerivedComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCoherent.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.Injectives.DerivedCategory.ArbitraryModel
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison

/-!
# The definitions on coherent modules inside the quasi-coherent modules

For an algebraic space `X`, coherence as a property of the objects of `Qcoh(X)`, and the inclusion
`coh(X) ⥤ Qcoh(X)`.  The inclusion is exact, so that it has a derived functor.  The API is in
`AlgebraicSpace/DerivedCategoriesOfSpaces/Coherent/SerreClass.lean`.

## Main definitions

* `DCAG.AlgebraicSpace.cohInQcoh`: coherence, as a property of objects of `Qcoh(X)`.
* `DCAG.AlgebraicSpace.cohToQcoh`: the inclusion `coh(X) ⥤ Qcoh(X)`.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Remark 4.5, Lemmas 4.6 and 4.7.
* [Stacks] The Stacks Project, Tag 07UA.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (X : AlgebraicSpaces B S hS)

/-- Coherence (AxiomMath's `Space.IsCoherent`, Stacks 07UA) as a property of the objects of
`Qcoh(X)`.  It is an abbreviation, so that Mathlib's instances for inverse images of object
properties apply. -/
abbrev cohInQcoh : ObjectProperty (QuasicoherentSheaves.{u, u} B S hS X.1 X.2) :=
  (isCoherent.{u, u} B S hS X.1 X.2).inverseImage (quasicoherentSheavesι B S hS X)

/-- The inclusion `coh(X) ⥤ Qcoh(X)` of the coherent into the quasi-coherent `𝒪_X`-modules. -/
def cohToQcoh : CoherentModules.{u, u} B S hS X.1 X.2 ⥤
    QuasicoherentSheaves.{u, u} B S hS X.1 X.2 :=
  ObjectProperty.ιOfLE fun _ hM ↦ hM.toIsQuasicoherentOnSite

instance : (cohToQcoh X).Additive where
  map_add := rfl

instance : (cohToQcoh X).Faithful :=
  inferInstanceAs (ObjectProperty.ιOfLE _).Faithful

instance : PreservesFiniteLimits (cohToQcoh X) :=
  have : PreservesFiniteLimits (cohToQcoh X ⋙ quasicoherentSheavesι B S hS X) :=
    inferInstanceAs (PreservesFiniteLimits (isCoherent.{u, u} B S hS X.1 X.2).ι)
  preservesFiniteLimits_of_reflects_of_preserves (cohToQcoh X) (quasicoherentSheavesι B S hS X)

instance : PreservesFiniteColimits (cohToQcoh X) :=
  have : PreservesFiniteColimits (cohToQcoh X ⋙ quasicoherentSheavesι B S hS X) :=
    inferInstanceAs (PreservesFiniteColimits (isCoherent.{u, u} B S hS X.1 X.2).ι)
  preservesFiniteColimits_of_reflects_of_preserves (cohToQcoh X) (quasicoherentSheavesι B S hS X)

end DCAG.AlgebraicSpace
