/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpectrum/NoetherianModelClauses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProjNoetherian.Basic

/-!
# The projective spectrum of a Noetherian ring

## Main results

* `isLocallyNoetherian_proj`: the projective spectrum of a Noetherian graded ring is locally
  Noetherian.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0B5Q
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace DCAG.AlgebraicGeometry.Proj

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The projective spectrum of a Noetherian graded ring is locally Noetherian. -/
theorem isLocallyNoetherian_proj [IsNoetherianRing A] :
    IsLocallyNoetherian (AlgebraicGeometry.Proj 𝒜) := by
  have : IsNoetherian (AlgebraicGeometry.Proj 𝒜) := isNoetherian_proj 𝒜
  infer_instance

end DCAG.AlgebraicGeometry.Proj
