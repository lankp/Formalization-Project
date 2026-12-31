/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/SupportClosedSubset/QuasicoherentSupportedComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleShift
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
import Preliminaries.Tags.EgaSgaAttribute

/-!
# `D_QCoh(𝒪_X)` is a strictly full triangulated subcategory

Quasi-coherent modules form a weak Serre subcategory ([Stacks, Tag 06VT]), so the complexes with
quasi-coherent cohomology form a strictly full triangulated subcategory of `D(𝒪_X)`
([Stacks, Tag 06UP]), in the standard model of the derived category.

## References

* [Stacks, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks, Tag 06UP](https://stacks.math.columbia.edu/tag/06UP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.Pretriangulated

universe u

namespace DCAG.Perfect.SupportedQuasicoherent

-- A locally small model is a global instance here; the standard model has to win over it.
attribute [local instance 10000] HasDerivedCategory.standard

variable (X : Scheme.{u})

/-- Quasi-coherent cohomology is a triangulated subcategory of `D(𝒪_X)`: quasi-coherent
modules are a weak Serre subcategory ([Stacks, Tag 06VT]), so [Stacks, Tag 06UP] applies. -/
instance derivedQuasiCoherent_isTriangulated :
    (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsTriangulated :=
  DerivedCategoryB.derivedCategoryB_isTriangulated _
    (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre X)

/-- Quasi-coherent cohomology is a strictly full subcategory of `D(𝒪_X)`. -/
instance derivedQuasiCoherent_isClosedUnderIsomorphisms :
    (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms _
    (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre X)

end DCAG.Perfect.SupportedQuasicoherent
