/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/AffineTwistSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProjSaturation.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraGrading
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections of the first twist on the projective bundle of a module

Let `A` be a commutative ring and `M` an `A`-module. The projective bundle of `M̃` over
`Spec A` is `𝐏(M̃) = Proj(Sym_A(M))`, and the canonical map
`Sym¹(M̃) → π_* 𝒪_{𝐏(M̃)}(1)` of Stacks 01OB reads on global sections as a map

`M = Sym¹_A(M) → Γ(Proj(Sym_A(M)), 𝒪(1))`.

This file constructs that map and gives the criterion for an element to die under it: it is
enough that the element be killed by every degree-one element of the symmetric algebra. The
criterion is sharp enough to witness non-injectivity, which is what Stacks 01OC does.

## Main definitions

* `SymmetricAlgebra.grading`: the grading of `Sym_A(M)` by symmetric powers, whose `Proj` is the
  projective bundle of `M̃`.
* `SymmetricAlgebra.toGradingOne`: `M` as the degree-one part of `Sym_A(M)`.

## Implementation notes

The vanishing criterion is
`AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection_eq_zero_of_annihilating_degree`, which
asks for a whole homogeneous component annihilating the element and for the graded ring to be
generated in degree one over its degree-zero part. Here the component is the degree-one one and
the generation hypothesis is
`SymmetricAlgebra.adjoin_symmetricPower_one_eq_top`, so neither has to be assumed.

Everything is stated for an abstract `A` with `[CommRing A]`. That matters at the point of use:
when `A` is a quotient ring, elaborating `SymPow.symmetricPower n A _` against an ascription
`Submodule A _` picks the quotient's own `Semiring` instance on one side and `Ring.toSemiring` on
the other, and the `AddSubgroupClass (Submodule A _) _` that the `Proj` API needs is then not
found. Instantiating a statement proved for abstract `A` derives every instance from the single
`CommRing` instance found at the application site and so does not meet that diamond.

## References

* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace SymmetricAlgebra

variable (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]

/-- The grading of `Sym_A(M)` by its symmetric powers. `Proj` of this graded ring is the
projective bundle `𝐏(M̃)` of `M̃` over `Spec A`. -/
@[ega "II 1.7.1"]
public abbrev grading (n : ℕ) : Submodule A (SymmetricAlgebra A M) :=
  SymPow.symmetricPower n A M

/-- `M` as the degree-one part `Sym¹_A(M)` of the symmetric algebra. -/
public def toGradingOne : M →ₗ[A] grading A M 1 :=
  (ι A M).codRestrict _ fun m =>
    show ι A M m ∈ SymPow.symmetricPower 1 A M by
      rw [SymPow.symmetricPower, pow_one]
      exact LinearMap.mem_range_self _ m

/-- `toGradingOne` is `ι` followed by the inclusion of the degree-one part. -/
@[simp] public theorem coe_toGradingOne (m : M) :
    (toGradingOne A M m : SymmetricAlgebra A M) = ι A M m := rfl

end SymmetricAlgebra

end
