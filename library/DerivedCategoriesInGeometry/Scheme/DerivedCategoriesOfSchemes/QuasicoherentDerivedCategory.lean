/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/QcqsCoherator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian

/-!
# The triangulated subcategory `D_QCoh(𝒪_X)`

For a scheme `X` the objects of `D(𝒪_X)` with quasi-coherent cohomology form a triangulated
subcategory.

## Main definitions

* `DCAG.Duality.Coherator.quasiCoherentProp`: `D_QCoh(𝒪_X)` as a property of the objects of
  `D(𝒪_X)`.

## References

* [Stacks, Tag 06UP](https://stacks.math.columbia.edu/tag/06UP)
* [Stacks, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  CategoryTheory.Pretriangulated

universe u

namespace DCAG.Duality.Coherator

/-- `D_QCoh(𝒪_X)`, the complexes of `𝒪_X`-modules with quasi-coherent cohomology, as a property of
the objects of `D(𝒪_X)`. -/
abbrev quasiCoherentProp (X : Scheme.{u}) : ObjectProperty (DerivedCategory X.Modules) :=
  DerivedCategoryB.derivedCategoryB (A := X.Modules) (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-- `D_QCoh(𝒪_X)` is a triangulated subcategory of `D(𝒪_X)`. -/
instance isTriangulated_quasiCoherentProp (X : Scheme.{u}) : (quasiCoherentProp X).IsTriangulated :=
  DerivedCategoryB.derivedCategoryB_isTriangulated (A := X.Modules) _
    (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre X)

end DCAG.Duality.Coherator
