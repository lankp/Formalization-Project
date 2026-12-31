/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/UnitStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Order.WithBotTop
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.DimensionFunction
public import Preliminaries.Topology.Irreducible.GenericPoints
public import Preliminaries.Topology.Sober.Generization
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.ConstructionsOfSchemes.MeromorphicGenericPointDecomposition.Quasicoherent
public import SchemeTheory.Divisors.Meromorphic.SectionTransport
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Globalization
public import SchemeTheory.Divisors.MeromorphicSectionsConstant
public import SchemeTheory.Divisors.NoEmbeddedPoints
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme

/-!
# The structure sheaf as a module

## Main definitions

* `DCAG.UnitStalk.unitModule`: the structure sheaf of `X` as an object of `X.Modules`

## References

* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.UnitStalk

variable (X : Scheme.{u})

/-- The structure sheaf of a scheme as a module over itself.  It is an abbreviation that only fixes
the type `X.Modules`, which instance search does not unfold. -/
abbrev unitModule : X.Modules := SheafOfModules.unit X.ringCatSheaf

end DCAG.UnitStalk
