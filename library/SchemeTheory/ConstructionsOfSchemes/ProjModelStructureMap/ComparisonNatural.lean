/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjModelStructureMap/ComparisonNatural.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import SchemeTheory.ConstructionsOfSchemes.ProjBaseChange.IsIso
public import SchemeTheory.ConstructionsOfSchemes.ProjModelStructureMap.CoefficientBaseChangeCartesian
public import SchemeTheory.ConstructionsOfSchemes.Blowup.ProjBaseChangeGlobal

/-!
# The comparison of the two models of projective space is natural in the coefficient ring

For every ring homomorphism `f : R →+* S` the square

```
Proj S[T₀, …, Tₙ]  ---- projModelIso S ---->  ℙⁿ_S
       |                                        |
  projModelMap f                   projectiveSpaceOverRingMap f
       v                                        v
Proj R[T₀, …, Tₙ]  ---- projModelIso R ---->  ℙⁿ_R
```

commutes.

## References

* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HomogeneousIdeal Graded

universe v u

namespace DCAG.ProjectiveCohomology

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### The coordinate-pinned comparison is the model comparison -/

section PolynomialComparison

open DCAG.AlgebraicGeometry.ProjPolyChart DCAG.AlgebraicGeometry.RelativeProj

variable (R S : Type u) [CommRing R] [CommRing S]

/-- The two structure morphisms of `Proj R[T₀, …, Tₙ]` over `Spec R` agree. -/
theorem projToSpecCoeff_eq_projModelToSpec (n : ℕ) :
    projToSpecCoeff R n = projModelToSpec R n := by
  rw [projToSpecCoeff, projModelToSpec_eq, polyDegreeZeroHom_eq_ofHom_algebraMap,
    DCAG.ProjBaseChange.projZeroRingHom'_comp_algebraMap]

end PolynomialComparison

end DCAG.ProjectiveCohomology
