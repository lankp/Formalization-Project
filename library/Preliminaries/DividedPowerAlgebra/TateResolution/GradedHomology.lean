/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/GradedHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Quotient.Defs
public import Preliminaries.DividedPowerAlgebra.TateResolution.Homology.GradedAlgebra

/-!
# The homology of a differential graded algebra in one degree

## Main definitions

* `DividedPowers.TateResolution.gradeCycles`, `gradeBoundaries`: the cycles and the boundaries of
  degree $n$, as submodules of $A_n$.
* `DividedPowers.TateResolution.gradeHomology`: their quotient.

## References

* [Stacks Project, Tag 09PK](https://stacks.math.columbia.edu/tag/09PK)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d : A →ₗ[R] A)
  [IsDifferentialGradedAlgebra 𝒜 d]

/-- The cycles of degree $n$. -/
def gradeCycles (n : ℕ) : Submodule R (𝒜 n) :=
  Submodule.comap (𝒜 n).subtype (LinearMap.ker d)

/-- The images in $A_n$ of the elements of degree $n + 1$. -/
def gradeBoundaries (n : ℕ) : Submodule R (𝒜 n) :=
  Submodule.comap (𝒜 n).subtype (LinearMap.range (d.comp (𝒜 (n + 1)).subtype))

omit [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 d] in
/-- An element of $A_n$ is a boundary if it is the image of an element of degree $n + 1$. -/
@[simp]
theorem mem_gradeBoundaries_iff {n : ℕ} {x : 𝒜 n} :
    x ∈ gradeBoundaries 𝒜 d n ↔ ∃ y : A, y ∈ 𝒜 (n + 1) ∧ d y = (x : A) := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(y : A), y.property, hy⟩
  · rintro ⟨y, hy, hdy⟩
    exact ⟨⟨y, hy⟩, hdy⟩

/-- Quotients of the cycles of degree $n$. The instance of Mathlib is not found, since the additive
structures of the submodule $A_n$ agree only by unfolding. -/
instance hasQuotientGradeCycles (n : ℕ) :
    HasQuotient (gradeCycles 𝒜 d n) (Submodule R (gradeCycles 𝒜 d n)) :=
  @Submodule.hasQuotient R (gradeCycles 𝒜 d n) CommRing.toRing
    (Submodule.addCommGroup (gradeCycles 𝒜 d n)) (Submodule.module (gradeCycles 𝒜 d n))

/-- The homology of degree $n$. It is an abbreviation so that the module structure of the quotient
is found. -/
abbrev gradeHomology (n : ℕ) : Type v :=
  (gradeCycles 𝒜 d n) ⧸ ((gradeBoundaries 𝒜 d n).comap (gradeCycles 𝒜 d n).subtype)

end DividedPowers.TateResolution
