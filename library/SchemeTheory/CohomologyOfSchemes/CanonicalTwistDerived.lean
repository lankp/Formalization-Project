/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/CanonicalTwistDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import SchemeTheory.CohomologyOfSchemes.CanonicalTwist
public import SchemeTheory.CohomologyOfSchemes.TwistQuasiCoherentDerived

/-!
# Modules in degree zero of the derived category

A module on a scheme, as an object in degree zero of the derived category, has no cohomology in
negative degrees.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.isGE_singleFunctor_obj`: this statement.
-/

@[expose] public noncomputable section

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.ProjectiveSpace.Cohomology

/-- The object `M[0]` of the derived category has no cohomology in negative degrees. -/
theorem isGE_singleFunctor_obj (X : Scheme.{u}) (M : X.Modules) :
    ((DerivedCategory.singleFunctor X.Modules 0).obj M).IsGE 0 :=
  inferInstance

end DCAG.ProjectiveSpace.Cohomology
