/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjModelStructureMap/ComparisonNatural.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjBaseChange.IsIso
public import SchemeTheory.ConstructionsOfSchemes.ProjModelStructureMap.CoefficientBaseChangeCartesian
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Comparison
public import SchemeTheory.MorphismsOfSchemes.FiniteMorphismProjective.ChartAlgebra
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.Basic

/-!
# The comparison of the two models of projective space is natural in the coefficient ring

`ConstructionsOfSchemes/ProjModelStructureMap/CoefficientBaseChangeCartesian.lean` builds
`DCAG.ProjectiveCohomology.projModelIso`, the isomorphism between `Proj R[T₀, …, Tₙ]` and the
library's model `AlgebraicGeometry.projectiveSpaceOverRing n R`, for an arbitrary coefficient
ring. That file records the two components of the comparison — the structure morphism and the
projection to the integral model — but says nothing about how the comparison varies with the
coefficient ring. This file supplies that: for every ring homomorphism `f : R →+* S` the square

```
Proj S[T₀, …, Tₙ]  ---- projModelIso S ---->  ℙⁿ_S
       |                                        |
  projModelMap f                   projectiveSpaceOverRingMap f
       v                                        v
Proj R[T₀, …, Tₙ]  ---- projModelIso R ---->  ℙⁿ_R
```

commutes.

The proof is the universal property of the library's model, which is a pullback of the integral
model over the terminal scheme: two morphisms into it agree as soon as their two components agree.
On the structure-morphism component the square is
`DCAG.ProjectiveCohomology.projModelMap_comp_projModelToSpec` together with
`AlgebraicGeometry.projectiveSpaceOverMap_fst`; on the integral-model component it is the
functoriality of `DCAG.ProjectiveCohomology.projModelMap` together with
`AlgebraicGeometry.projectiveSpaceOverMap_snd`, the functoriality being
`AlgebraicGeometry.Proj.map_comp` and the fact that the integers are initial among rings.

## Implementation notes

`AlgebraicGeometry.Proj.map` takes the containment of irrelevant ideals as a second, proof-valued
argument whose type mentions the first. Rewriting the first argument underneath it is therefore a
dependent rewrite; `DCAG.ProjectiveCohomology.Proj_map_congr` does it once, by substituting the
equality of graded homomorphisms and appealing to proof irrelevance, so that no consumer has to
build a motive by hand.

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

/-- The structure morphism of the polynomial model used by the coordinate-pinned comparison is
the one used by the model comparison: the two spellings of the identification of `R` with the
degree-zero part of the total-degree grading agree. -/
theorem projToSpecCoeff_eq_projModelToSpec (n : ℕ) :
    projToSpecCoeff R n = projModelToSpec R n := by
  rw [projToSpecCoeff, projModelToSpec_eq, polyDegreeZeroHom_eq_ofHom_algebraMap,
    DCAG.FiniteMorphismProjective.projZeroRingHom'_comp_algebraMap]

end PolynomialComparison

end DCAG.ProjectiveCohomology

end
