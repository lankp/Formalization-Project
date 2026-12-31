/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TwistQuasiCoherentDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CohomologyHypercohomology
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.CohomologyOfSchemes.CoefficientScalars

/-!
# Global sections on projective space over the coefficients

## Main results

* `globalSectionsOver_projToSpecCoeff`: the global sections of modules on `ℙⁿ_R`, as modules over
  `R`, are the sections over the whole space with restricted scalars.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01XT
-/

@[expose] public noncomputable section

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open DCAG.ProjectiveCohomology (polyGrading isQuasicoherent_twistingSheaf)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.ProjectiveSpace.Cohomology

variable (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)

/-! ### Global sections -/

/-- The global sections of modules on `ℙⁿ_R`, as modules over `R`, are the sections over the whole
space with restricted scalars. -/
theorem globalSectionsOver_projToSpecCoeff :
    AlgebraicGeometry.globalSectionsOver (projToSpecCoeff R n) =
      DCAG.Cohomology.sectionsFunctor
          (AlgebraicGeometry.Proj (polyGrading R n)) ⊤ ⋙
        ModuleCat.restrictScalars.{u} (coeffScalar R n) :=
  rfl

end DCAG.ProjectiveSpace.Cohomology
