/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjRepresentsF1/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.SectionRing

/-!
# The functor of invertible degree-one quotients of a graded algebra

Let `S` be a scheme and `A` a commutative, nonnegatively graded, quasi-coherent graded
`𝒪_S`-algebra. The functor sends a scheme `f : T ⟶ S` over `S` to the set of surjective maps `f^*A ⟶
T(L)` of graded `𝒪_T`-algebras with `L` invertible, up to strict isomorphism ([Stacks, Tag 01O4]).

## Main definitions

* `DCAG.AlgebraicGeometry.ProjRepresentsF1.IsGeneratedInDegreeOne`: The graded algebra is generated
  in degree one: over every affine open of the base, the degree-one part generates the ring of
  homogeneous sections as an algebra over the degree-zero part.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.AlgebraicGeometry.ProjRepresentsF1

universe u

/-! ### The tensor algebras, as a hypothesis -/

variable {S : Scheme.{u}} (A : SheafGradedAlgebra.{u} S)

/-! ### Generation in degree one -/

/-- The graded algebra is generated in degree one: over every affine open of the base, the
degree-one part generates the ring of homogeneous sections as an algebra over the degree-zero
part. -/
def IsGeneratedInDegreeOne : Prop :=
  ∀ (U : S.Opens), IsAffineOpen U →
    Algebra.adjoin (A.grading U 0) (A.grading U 1 : Set (A.sectionRing U)) = ⊤

/-! ### Pairs: an invertible sheaf and a degree-one-surjective graded map to its tensor
algebra -/

end DCAG.AlgebraicGeometry.ProjRepresentsF1
