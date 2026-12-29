/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/GradedHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DividedPowerAlgebra.TateResolution.Homology.GradedAlgebra
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.DividedPowerAlgebra.TateResolution.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Extension
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Uniqueness
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Existence

/-!
# Graded homology of a differential graded algebra

Let `A` be a nonnegatively graded algebra with a differential `d` that lowers degrees by one.
Because `d` is homogeneous, the cycles and the boundaries of `A` are spanned by their homogeneous
elements, and the homology splits into one quotient for each degree: the degree-`n` cycles are the
elements of `𝒜 n` killed by `d`, the degree-`n` boundaries are the differentials of the elements
of `𝒜 (n + 1)`, and `gradeHomology 𝒜 d n` is their quotient.

The degree-`n` homology is compared with two other models of homology. In degree zero the
differential vanishes identically, so there is no kernel to take and the quotient is the one used
by `degreeZeroHomology`. In every degree the quotient is the degree-`n` graded piece of the total
homology `Homology d`, which is the span of the classes of the degree-`n` cycles; the comparison is
an isomorphism precisely because a homogeneous element that is a boundary at all is the
differential of a homogeneous element one degree up.

## Main definitions

* `DividedPowers.TateResolution.gradeCycles` and
  `DividedPowers.TateResolution.gradeBoundaries` — the degree-`n` cycles inside `𝒜 n` and the
  degree-`n` elements that are differentials of degree-`n + 1` elements.
* `DividedPowers.TateResolution.gradeHomology` — the degree-`n` homology, as a quotient of the
  degree-`n` cycles.

## Implementation notes

The degree-`n` cycles and boundaries are submodules of `𝒜 n` rather than of `A`, so that the
degree-`n` homology is a quotient of a module of degree-`n` elements and matches the shape of
`degreeZeroHomology`. The comparison with the total homology is obtained from the first
isomorphism theorem applied to the map sending a degree-`n` cycle to its class: its range is the
graded piece because that piece is spanned by such classes, and its kernel is the degree-`n`
boundaries because a homogeneous boundary has a homogeneous preimage.

Quotients of the degree-`n` cycles need the `HasQuotient` instance of this file, because the
generic one of `Mathlib` is stated for an additive group written as such: the degree-`n` cycles
are a submodule of a submodule of `A`, and for them the additive monoid structure is found
through `Submodule.addCommMonoid` instead, which is only definitionally the one that instance
asks for.

## References

* [Stacks Project, Tag 09PK](https://stacks.math.columbia.edu/tag/09PK)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d : A →ₗ[R] A)
  [IsDifferentialGradedAlgebra 𝒜 d]

/-- The degree-`n` cycles of a differential graded algebra: the degree-`n` elements killed by
the differential. -/
public def gradeCycles (n : ℕ) : Submodule R (𝒜 n) :=
  Submodule.comap (𝒜 n).subtype (LinearMap.ker d)

/-- The degree-`n` boundaries of a differential graded algebra: the degree-`n` elements that are
differentials of degree-`n + 1` elements. -/
public def gradeBoundaries (n : ℕ) : Submodule R (𝒜 n) :=
  Submodule.comap (𝒜 n).subtype (LinearMap.range (d.comp (𝒜 (n + 1)).subtype))

omit [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 d] in
/-- A degree-`n` element is a degree-`n` boundary if and only if it is the differential of a
degree-`n + 1` element. -/
@[simp]
public theorem mem_gradeBoundaries_iff {n : ℕ} {x : 𝒜 n} :
    x ∈ gradeBoundaries 𝒜 d n ↔ ∃ y : A, y ∈ 𝒜 (n + 1) ∧ d y = (x : A) := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(y : A), y.property, hy⟩
  · rintro ⟨y, hy, hdy⟩
    exact ⟨⟨y, hy⟩, hdy⟩

/-- Quotients of the degree-`n` cycles by a submodule of them.

This is `Submodule.hasQuotient`, which does not apply as it stands: the additive structure of
`𝒜 n` is found through `Submodule.addCommMonoid`, while a submodule of a submodule of `𝒜 n`
needs it through `AddCommGroup.toAddCommMonoid`, and the two are only definitionally equal. -/
public instance hasQuotientGradeCycles (n : ℕ) :
    HasQuotient (gradeCycles 𝒜 d n) (Submodule R (gradeCycles 𝒜 d n)) :=
  @Submodule.hasQuotient R (gradeCycles 𝒜 d n) CommRing.toRing
    (Submodule.addCommGroup (gradeCycles 𝒜 d n)) (Submodule.module (gradeCycles 𝒜 d n))

/-- The degree-`n` homology of a differential graded algebra: the degree-`n` cycles modulo the
degree-`n` boundaries. -/
public abbrev gradeHomology (n : ℕ) : Type v :=
  (gradeCycles 𝒜 d n) ⧸ ((gradeBoundaries 𝒜 d n).comap (gradeCycles 𝒜 d n).subtype)

end DividedPowers.TateResolution

end
