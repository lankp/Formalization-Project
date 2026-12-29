/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory

/-!
# The algebraic-space layer: entry point

GL26 §2.2 (`sec:preliminaries_stacks`) works with algebraic spaces over a fixed base scheme,
following the Stacks Project.  This library builds GL26's notions on AxiomMath/Stacks' definitions
(`AlgebraicGeometry.AlgebraicSpaces`, the small étale site, `D(𝒪_X)`, `D_QCoh`); see
`results/AXIOMMATH_MAP.md` for the reading of each definition against its source.  This file only
fixes the base imports.  The notions are in
`AlgebraicSpace/DerivedCategoriesOfSpaces/DerivedCategory/Defs.lean` (`D`, `D_qc`, `D^b_qc`,
`D^-_coh`,
`D^b_coh`, `Perf`, support, `D_{qc,T}`, `Lf^*`, `Rf_*`, `⊗^L`),
`library/TopicsForDerivedCategoriesInGeometry/RelativelyPerfect/Defs.lean` (GL26 Definitions 4.1 and
5.1),
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/IntegralTransform/Defs.lean`
(`Φ_K`) and
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/DqcFunctors/Defs.lean`
(the functors on `D_qc`).

## References

* [GL26, §2.2]
-/

public section
