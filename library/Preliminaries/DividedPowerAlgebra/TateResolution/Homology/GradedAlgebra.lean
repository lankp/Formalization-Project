/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/Homology/GradedAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Differential graded algebras

## Main definitions

* `DividedPowers.TateResolution.IsDifferentialGradedAlgebra`: a differential on a graded algebra
  makes it a differential graded algebra.

## References

* [Stacks Project, Tag 09PK](https://stacks.math.columbia.edu/tag/09PK)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

/-- A linear map $d$ makes a graded algebra $A$ a differential graded algebra: $d$ lowers degrees
by one, $d^2 = 0$, and $d(xy) = d(x)y + (-1)^i x\,d(y)$ for $x$ of degree $i$. -/
class IsDifferentialGradedAlgebra {R : Type u} {A : Type v} [CommRing R] [Ring A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d : A →ₗ[R] A) : Prop where
  /-- The differential is zero in degree zero. -/
  d_grade_zero : ∀ {x : A}, x ∈ 𝒜 0 → d x = 0
  /-- The differential lowers degrees by one. -/
  d_mem : ∀ {n : ℕ} {x : A}, x ∈ 𝒜 (n + 1) → d x ∈ 𝒜 n
  /-- The square of the differential is zero. -/
  d_sq_zero : ∀ x : A, d (d x) = 0
  /-- The Leibniz rule with signs. -/
  leibniz : ∀ {i j : ℕ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j →
    d (x * y) = d x * y + (-1 : R) ^ i • (x * d y)

end DividedPowers.TateResolution
