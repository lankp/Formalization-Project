/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/RepresentabilityTheorem/PerfectDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.RepresentabilityTheorem.ProperOverField
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorInternalHom
public import Preliminaries.CohomologyOnSites.DerivedLocality.InvertibilityOnACovering
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationPerfect
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualAtTheSpaceHypothesis
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
public import Preliminaries.MoreOnAlgebra.Perfect.ModelIndependence
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafHomExactness
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSheafHomContravariantCommShift

/-!
# The dual on `D_perf(𝒪_X)` at the locally small model

Let `X` be a scheme. The dual `E ↦ E^∨ = R𝓗om(E, 𝒪_X)` of [Stacks, Tag 08DQ] is constructed at
the standard model of `D(𝒪_X)`. This file carries it to the locally small model, at which
`D_perf(𝒪_X)` is `AlgebraicGeometry.perfectDerived`, along the triangulated comparison
equivalence `DCAG.Perfect.derivedEquivalence`, and records there the properties the proof
of [Stacks, Tag 0H4A] uses: the dual of a perfect object is perfect, the dual reverses
distinguished triangles ([Stacks, Tag 08I0]), it commutes with the shift up to a sign of the
degree, it is additive and linear over the base field, and the biduality map is a natural
isomorphism on perfect objects.

## References

* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Tag 08I0](https://stacks.math.columbia.edu/tag/08I0)
* [Stacks Project, Tag 0H4A](https://stacks.math.columbia.edu/tag/0H4A)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
attribute [local instance] CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts
open Opposite DCAG.Cohomology.PerfectComplexes

universe u

namespace DCAG.AlgebraicGeometry.DerivedVarieties.Representability

section Duality

variable (Y : Scheme.{u})

local notation "Dstd" => @DerivedCategory Y.Modules _ _ (HasDerivedCategory.standard Y.Modules)

/-- The shift functors of the standard model of `D(𝒪_X)` are additive. -/
instance standard_shiftFunctor_additive (n : ℤ) : (shiftFunctor Dstd n).Additive :=
  @DerivedCategory.instAdditiveShiftFunctorInt _ _ _ (HasDerivedCategory.standard Y.Modules) n

end Duality

section Linear

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] AlgebraicGeometry.modulesLinear

local notation "Dstd" =>
  @DerivedCategory X.left.Modules _ _ (HasDerivedCategory.standard X.left.Modules)

end Linear

end DCAG.AlgebraicGeometry.DerivedVarieties.Representability

end
