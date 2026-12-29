/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpectrum/NoetherianModelClauses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProjNoetherian.Basic

/-!
# The structural morphism of the projective spectrum of a Noetherian graded algebra

Let `A` be a graded algebra over a commutative ring `R`, nonnegatively graded by submodules
`𝒜 : ℕ → Submodule R A`.  Its projective spectrum carries the structural morphism
`Proj 𝒜 ⟶ Spec R`, the composite of `AlgebraicGeometry.Proj.toSpecZero` with the morphism of
affine spectra induced by `R → 𝒜 0`.  This file records which finiteness properties of that
morphism follow from `A` being a Noetherian ring, and which need a finiteness hypothesis over
`R` itself.

## Main results

* `isLocallyNoetherian_proj`: `Proj 𝒜` is locally Noetherian as soon as `A` is Noetherian.

## Implementation notes

The two statements that need only `IsNoetherianRing A` go through
`DCAG.AlgebraicGeometry.Proj.finiteType_of_isNoetherianRing`, which supplies
`Algebra.FiniteType (𝒜 0) A`, the hypothesis of Mathlib's instances for `Proj.toSpecZero`.

The finite-type statement is different in kind, and the difference is worth recording: it is a
statement about the morphism down to `Spec R`, so it needs `𝒜 0` to be of finite type over `R`,
and `IsNoetherianRing A` says nothing about that — a Noetherian graded algebra over a
non-Noetherian base need not have a degree-zero part of finite type over the base.  The
hypothesis is therefore carried separately, and the bridge from it to the morphism property is
explicit (`HasRingHomProperty.Spec_iff` and `RingHom.finiteType_algebraMap`): instance search
alone does not cross from `Algebra.FiniteType` to `RingHom.FiniteType` of the bundled
`CommRingCat` morphism.

## References

* [Stacks Project, Tag 0B5Q](https://stacks.math.columbia.edu/tag/0B5Q)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace DCAG.AlgebraicGeometry.Proj

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The projective spectrum of a Noetherian graded algebra is locally Noetherian. -/
public theorem isLocallyNoetherian_proj [IsNoetherianRing A] :
    IsLocallyNoetherian (AlgebraicGeometry.Proj 𝒜) := by
  have : IsNoetherian (AlgebraicGeometry.Proj 𝒜) := isNoetherian_proj 𝒜
  infer_instance

end DCAG.AlgebraicGeometry.Proj

end
