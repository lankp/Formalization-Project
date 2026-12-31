/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjRepresentsF1/TwistPowers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.Basic

/-!
# The twists as tensor powers

On a relative `Proj` whose graded algebra is generated in degree one, the canonical morphism from
the `n`-th tensor power of the first twist to the `n`-th twist is a morphism of invertible modules.
It is an isomorphism for every `n ≥ 0` if and only if it is an epimorphism for every `n ≥ 0`
([Stacks, Tag 01O4]).

## Main results

* `DCAG.AlgebraicGeometry.ProjRepresentsF1.isIso_twistMultiplicationMap_of_adjoin`: On an absolute
  `Proj` of a graded ring generated in degree one the multiplication of twists is an isomorphism, in
  all integer degrees: `𝒪(n) ⊗ 𝒪(m) ⟶ 𝒪(n + m)`.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01MW](https://stacks.math.columbia.edu/tag/01MW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjInvertibleLocus

namespace DCAG.AlgebraicGeometry.ProjRepresentsF1

universe u w

/-! ### The absolute input -/

section Absolute

variable {R : Type u} {σ : Type w} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- On an absolute `Proj` of a graded ring generated in degree one the multiplication of twists is
an isomorphism, in all integer degrees: `𝒪(n) ⊗ 𝒪(m) ⟶ 𝒪(n + m)`. -/
theorem isIso_twistMultiplicationMap_of_adjoin
    (hgen : Algebra.adjoin (𝒜 0) (𝒜 1 : Set R) = ⊤) (n m : ℤ) :
    IsIso (twistMultiplicationMap 𝒜 n m) := by
  have key := DCAG.AlgebraicGeometry.TwistTensor.isIso_twistMultiplicationMap_of_ratioLocus_eq_top
      𝒜 (k := 1)
      (DCAG.AlgebraicGeometry.ProjTwistMono.ratioLocus_eq_top_of_adjoin_coe_degree_one 𝒜 hgen 1)
      n m
  revert key
  rw [Nat.cast_one, one_mul, one_mul]
  exact id

/-- The standard opens of the homogeneous elements of degree one cover an absolute `Proj` of a ring
generated in degree one. -/
theorem iSup_basicOpen_degreeOne_eq_top
    (hgen : Algebra.adjoin (𝒜 0) (𝒜 1 : Set R) = ⊤) :
    (⨆ f : 𝒜 1, AlgebraicGeometry.Proj.basicOpen 𝒜 (f : R)) = ⊤ :=
  AlgebraicGeometry.Proj.iSup_basicOpen_eq_top' 𝒜 (fun f : 𝒜 1 ↦ (f : R))
    (fun f ↦ ⟨1, f.2⟩)
    (by rw [DCAG.AlgebraicGeometry.ProjTwistMono.range_coe_degree_one]; exact hgen)

end Absolute

end DCAG.AlgebraicGeometry.ProjRepresentsF1
