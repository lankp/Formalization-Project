/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/Homology/GradedAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.DividedPowerAlgebra.TateResolution.Basic

/-!
# Divided powers on the homology of a differential graded algebra

Let `B` be a strictly graded-commutative nonnegatively graded algebra with a differential `d`
that lowers degrees by one, and let divided powers on its positive even part be compatible with
`d`. The homology `ker d / im d` is again a graded algebra, and the files of this directory
transport the divided powers to it: the operations are defined on a class by applying `γₙ` to a
homogeneous cycle representative, which is well defined because two representatives of the same
class differ by a boundary and `γₙ` of a boundary differs from `γₙ` of the other representative
by a boundary again.

Independence of the representative is the only delicate point, and it is where the hypothesis
enters that the structure comes from a surjective morphism `f : A → B` of divided-power
differential graded algebras whose source has vanishing homology in positive degrees. Given two
homogeneous cycles `x`, `y` of the same positive even degree with `y - x` a boundary, one lifts
`x` and a preimage of `y - x` along `f` and expands `γₙ y` by the convolution formula; every term
but `γₙ x` carries a positive divided power of a boundary, which is itself a boundary.

This file defines the differential graded algebra predicate, cycles, boundaries and homology,
and constructs the ring, algebra and grading on cycles and on homology. The independence of the
representative is in
`StacksFrontier.RingTheory.DividedPowers.TateResolution.Homology.Representative`
and the divided power structure on homology in
`StacksFrontier.RingTheory.DividedPowers.TateResolution.Homology.DividedPowerStructure`.

## Main definitions

* `DividedPowers.TateResolution.IsDifferentialGradedAlgebra` records the differential axioms for
  the concrete nonnegative grading used by the divided-power results of this directory.

## Main results

* `DividedPowers.TateResolution.dividedPowerStructureOnHomology_of_surjective` (in
  `StacksFrontier.RingTheory.DividedPowers.TateResolution.Homology.DividedPowerStructure`) equips
  the homology quotient with its graded algebra and divided power structures, and records that the
  quotient map is a morphism of all the structures involved.

## Implementation notes

Homology is formed as a quotient of the kernel of the differential by its image. The conclusion
constructs the ring, algebra, graded ring and divided power structures on that quotient. The
equations for zero, addition, and scalar multiplication require the constructed structures to
extend the quotient's canonical module structure, so they are part of the statement. The
concrete differential graded algebra predicate supplies the axioms that the compatibility
predicate of Tag 09PJ deliberately omits.

## References

* [Stacks Project, Tag 09PK](https://stacks.math.columbia.edu/tag/09PK)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w t

/-- The differential axioms on a nonnegatively graded algebra.  The differential lowers degree
by one, is square-zero, and satisfies the signed Leibniz rule on homogeneous elements. -/
public class IsDifferentialGradedAlgebra {R : Type u} {A : Type v} [CommRing R] [Ring A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d : A →ₗ[R] A) : Prop where
  /-- The differential vanishes in degree zero. -/
  d_grade_zero : ∀ {x : A}, x ∈ 𝒜 0 → d x = 0
  /-- The differential lowers every positive degree by one. -/
  d_mem : ∀ {n : ℕ} {x : A}, x ∈ 𝒜 (n + 1) → d x ∈ 𝒜 n
  /-- Applying the differential twice gives zero. -/
  d_sq_zero : ∀ x : A, d (d x) = 0
  /-- The differential satisfies the signed Leibniz rule on homogeneous elements. -/
  leibniz : ∀ {i j : ℕ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j →
    d (x * y) = d x * y + (-1 : R) ^ i • (x * d y)

end DividedPowers.TateResolution
