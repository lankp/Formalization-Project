/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedPullbackAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.FlatTorIndependent
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Criterion
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Criterion
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Mathlib.RingTheory.Finiteness.Quotient
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackAmplitude
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.UnitComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.KoszulLiftSheaf

/-!
# The stalk of the structure sheaf as a module

For a scheme `Z` and a point `z` the stalk at `z` of the `𝒪_Z`-module `𝒪_Z` is the module `𝒪_{Z,z}`
over the local ring `𝒪_{Z,z}`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.TorAmplitude

universe u

namespace AlgebraicGeometry.DerivedPullbackAmplitude

attribute [local instance 10000] HasDerivedCategory.standard

section Stalks

open DCAG.ModuleSkyscraper

/-- The stalk of `𝒪_Z`, regarded as a module over itself, at a point `z` is the local ring
`𝒪_{Z,z}` regarded as a module over itself. -/
def modulesStalkUnitIso (Z : Scheme.{u}) (z : Z) :
    (modulesStalkFunctor Z z).obj (SheafOfModules.unit Z.ringCatSheaf) ≅
      ModuleCat.of (Z.presheaf.stalk z) (Z.presheaf.stalk z) :=
  (DCAG.Ample.unitStalkEquiv Z z).toModuleIso

end Stalks

end AlgebraicGeometry.DerivedPullbackAmplitude

end
