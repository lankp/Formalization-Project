/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/Representative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Preliminaries.CohomologyOfSheaves.BoundedApproximation
public import Preliminaries.CohomologyOfSheaves.TriangleLemmas
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.LocalNullHomotopyOverSlices
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs

/-!
# Pseudo-coherence does not depend on the representative

Let `X` be a ringed space and let `E` be an object of the derived category of `𝒪_X`-modules.

* If `E` is represented by a complex `K` which, on a neighbourhood of every point, receives a
  map *in the derived category* from a strictly perfect complex that is an isomorphism on
  cohomology above `m` and an epimorphism in degree `m`, then `E` is `m`-pseudo-coherent.
* Conversely, if `E` is `m`-pseudo-coherent, then *every* complex representing `E` is
  `m`-pseudo-coherent.

The content of both statements is that a map in the derived category out of a strictly perfect
complex is, after shrinking the neighbourhood, induced by an actual map of complexes
(`DCAG.Cohomology.exists_local_complex_map`, Stacks 08C9), and that this replacement does not
destroy the two conditions on cohomology, because restriction to an open subspace is exact. The
second statement follows from the first: the isomorphism between two representatives of `E`
restricts to an isomorphism in the derived category of the open subspace, along which the given
derived map is transported.

## Implementation notes

The shrinking happens inside the restricted ringed space `X|_U`, and the result is a statement
about an open subspace of `X|_U`; `AlgebraicGeometry.RingedSpace.nestedModulesEquivalence` and
`AlgebraicGeometry.RingedSpace.exists_strictlyPerfect_approximation_of_nested` move it back to
the corresponding open subspace of `X`. The latter is stated with a bound on the degrees of the
approximating complex, which is harmless here: a strictly perfect complex is bounded, so such a
bound always exists.

A derived category of `𝒪_V`-modules is needed for each open subspace `V` of `X|_U` as well. No
hypothesis is imposed for those: `HasDerivedCategory.standard` is used, which is legitimate
because the universe at which 08C9 is applied is free.

## References

* [Stacks Project, Lemma 20.46.9 (08CC)](https://stacks.math.columbia.edu/tag/08CC)
* [Stacks Project, Lemma 20.46.8 (08C9)](https://stacks.math.columbia.edu/tag/08C9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace

universe u d d'

variable {X : RingedSpace.{u, u}}

/-- A strictly perfect complex has no terms above some degree. -/
theorem exists_isZero_X_of_lt {Y : RingedSpace.{u, u}}
    {P : CochainComplex (OXMod.{u, u} Y) ℤ} (hP : IsStrictlyPerfect P) :
    ∃ r : ℤ, ∀ i : ℤ, r < i → IsZero (P.X i) := by
  obtain ⟨r, hr⟩ := hP.bounded.bddAbove
  refine ⟨r, fun i hi => ?_⟩
  by_contra h
  exact absurd (hr (by simpa only [Set.mem_ofPred_eq] using h)) (by omega)

end AlgebraicGeometry.RingedSpace

end
