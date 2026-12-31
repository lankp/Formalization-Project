/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.AdjointTriple

/-!
# The adjoint triple on `D_qc` of quasi-compact separated schemes

`DCAG.Mates.schemeDqcAdjointTriple` for the full subcategory of the quasi-compact separated
schemes: the case of [GL26, Remark 7.23 (3)] (`rem:abstract_nonsense_for_base_change3`).

## Main definitions

* `DCAG.Examples.isCompactSeparatedScheme`: the quasi-compact separated schemes.
* `DCAG.Examples.compactSeparatedSchemeDqcAdjointTriple`: the adjoint triple of
  pseudofunctors: `(Lf^*, Rf_*, f^×)` on `D_qc` of the quasi-compact separated schemes.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DCAG.Examples

open DCAG.CategoricalPreliminaries

universe u

/-- The quasi-compact separated schemes. -/
def isCompactSeparatedScheme : ObjectProperty Scheme.{u} :=
  fun X ↦ CompactSpace X ∧ X.IsSeparated

instance (X : isCompactSeparatedScheme.{u}.FullSubcategory) : CompactSpace X.obj := X.property.1

instance (X : isCompactSeparatedScheme.{u}.FullSubcategory) : QuasiSeparatedSpace X.obj :=
  have := X.property.2
  inferInstance

/-- **The adjoint triple of pseudofunctors** `(Lf^*, Rf_*, f^×)` on `D_qc` of the quasi-compact
separated schemes. -/
def compactSeparatedSchemeDqcAdjointTriple :
    AdjointTriple isCompactSeparatedScheme.{u}.FullSubcategory :=
  Mates.schemeDqcAdjointTriple isCompactSeparatedScheme.{u}

end DCAG.Examples
