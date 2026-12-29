/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/OrthogonalAcyclic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.OrthogonalResolutions
public import Preliminaries.DifferentialGradedAlgebra.Module.HomotopyCategory
public import Preliminaries.DifferentialGradedAlgebra.Module.QuasiIsomorphism
public import Preliminaries.Tags.StacksAttribute

/-!
# Orthogonality to the acyclic differential graded modules

Let `(A, d)` be a differential graded algebra and let `K(A)` be the homotopy category of right
differential graded `A`-modules. The modules orthogonal on the left, resp. on the right, to the
acyclic ones — those `P` with `Hom_{K(A)}(P, N) = 0`, resp. those `I` with
`Hom_{K(A)}(N, I) = 0`, for every acyclic `N` — are what the construction of the derived
functors out of `K(A)` is built on: they are the collections to which Stacks 06XN is applied,
and Stacks 09KM, resp. 09KS, says that the modules with property (P), resp. property (I),
belong to them.

This file provides the closure properties by which such a membership is actually established.
Both orthogonals are triangulated subcategories of `K(A)`, so they are closed under extensions;
the point of the lemmas below is to put that in terms of the *admissible short exact sequences*
of differential graded modules, which is the only form in which an extension is ever presented
in this chapter, by way of the triangle of Stacks 09K8. The left orthogonal is in addition
closed under direct sums and the right orthogonal under products, which is what a filtration
with direct-sum graded pieces needs.

## Main results

* `DifferentialGradedModule.mem_distTriang_of_isDistinguishedTriangle`: the chapter's predicate
  `IsDistinguishedTriangle` is membership in Mathlib's class of distinguished triangles of the
  pretriangulated structure of Stacks 09KH.
* `DifferentialGradedModule.associatedTriangle_mem_distTriang`: the triangle attached to an
  admissible short exact sequence is distinguished in that sense.
* `DifferentialGradedModule.leftOrthogonal_acyclic_of_iso` and `rightOrthogonal_acyclic_of_iso`:
  transfer along an isomorphism of differential graded modules.

## Implementation notes

*Which notion of distinguished triangle.* The pretriangulated structure on `K(A)` is the one
chosen by `DifferentialGradedModule.instPretriangulatedHomotopyCategory'`, and the only property
of that choice a client may use is `DifferentialGradedModule.distinguishedTriangles_eq`, which
identifies its distinguished triangles with `DifferentialGradedModule.IsDistinguishedTriangle`.
Everything below goes through that equality, so no second pretriangulated structure is
introduced and no property of the chosen one beyond the stated equality is relied upon.

*Universes.* The differential graded algebra and its modules live in a single universe:
`DifferentialGradedAlgebra : Type u → Type u`, and a module over it again lies in `Type u`. The
Stacks source is universe-polymorphic in the algebra and the module separately. Nothing below
depends on the universes being equal, so allowing separate universes would add universe
parameters without changing the content.

## References

* [Stacks Project, Tag 09KM](https://stacks.math.columbia.edu/tag/09KM) and
  [Tag 09KS](https://stacks.math.columbia.edu/tag/09KS) are the two statements these closure
  properties serve; the triangle of an admissible short exact sequence is
  [Tag 09K8](https://stacks.math.columbia.edu/tag/09K8), and the vanishing criterion along a
  distinguished triangle is [Tag 0149](https://stacks.math.columbia.edu/tag/0149).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

/- This file is stated against the admissible-sequence pretriangulated structure of Tag 09KH,
which is not an instance; it is activated here explicitly. -/
attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

namespace DifferentialGradedModule

universe u

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra R)

/-- The chapter's predicate `IsDistinguishedTriangle` is membership in the class of
distinguished triangles of the chosen pretriangulated structure on `K(A)`. -/
theorem mem_distTriang_of_isDistinguishedTriangle
    {T : Pretriangulated.Triangle (HomotopyCategory A)} (hT : IsDistinguishedTriangle A T) :
    T ∈ distTriang (HomotopyCategory A) := by
  rwa [distinguishedTriangles_eq]

/-- The triangle attached to an admissible short exact sequence of differential graded modules
is a distinguished triangle of `K(A)`. -/
theorem associatedTriangle_mem_distTriang {K L M : DifferentialGradedModule A}
    (f : Hom K L) (g : Hom L M) (hfg : IsAdmissibleShortExact f g) :
    associatedTriangle A f g hfg ∈ distTriang (HomotopyCategory A) :=
  mem_distTriang_of_isDistinguishedTriangle A
    (isDistinguishedTriangle_associatedTriangle A f g hfg)

/-- Orthogonality on the left to the acyclic modules transfers along an isomorphism of
differential graded modules. -/
theorem leftOrthogonal_acyclic_of_iso {M N : DifferentialGradedModule A} (e : M ≅ N)
    (hM : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj M)) :
    (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj N) :=
  (acyclic' A).leftOrthogonal.prop_of_iso ((toHomotopyCategory A).mapIso e) hM

end DifferentialGradedModule

end
