/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/StupidTruncationTriangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedComplexInduction

/-!
# The distinguished triangles of the stupid filtration of a bounded complex

Let `A` be an abelian category with a derived category and let `K` be a cochain complex of
objects of `A`.  The brutal (stupid) truncations `σ^{≥p}K` of
`library/Preliminaries/DerivedCategories/StupidTruncation.lean` fit into short exact sequences of
complexes

`0 ⟶ σ^{≥p+1}K ⟶ σ^{≥p}K ⟶ (single p).obj (Kᵖ) ⟶ 0`

(`DCAG.StupidTruncation.stupidTruncGEShortComplex_shortExact`, degreewise split).  This
module turns each of them into a *distinguished triangle* of `D(A)`

`σ^{≥p+1}K ⟶ σ^{≥p}K ⟶ Kᵖ[-p] ⟶ (σ^{≥p+1}K)⟦1⟧`,

and re-expresses the induction principle
`DCAG.DerivedCategory.BoundedInduction.property_of_bounded_complex` in terms of those
triangles.

The brutal truncation itself is Mathlib's `HomologicalComplex.stupidTrunc` of
`Mathlib/Algebra/Homology/Embedding/StupidTrunc.lean`, the inclusion `σ^{≥p}K ⟶ K` is
`HomologicalComplex.ιStupidTrunc`, and the triangles come from the short exact sequences through
`DerivedCategory.triangleOfSES_distinguished`.

## Main results

* `DCAG.DerivedCategory.BoundedInduction.property_of_bounded_complex_of_distTriang`: the
  induction principle of `BoundedComplexInduction.lean` with the extension hypothesis phrased
  for a distinguished triangle rather than for a short exact sequence of complexes.

## Implementation notes

The extension hypothesis is `P T.obj₁ → P T.obj₃ → P T.obj₂`, the orientation in which the two
outer vertices of the filtration step — the next truncation and the single term — give the
truncation itself.  Nothing is lost by fixing the orientation: a property that has the other
two closure properties of a triangulated functor can rotate, since
`property_of_bounded_complex_of_distTriang` quantifies over all distinguished triangles and the
triangles of the filtration are available by name.

`property_of_bounded_complex_stupidTruncGE` is stated for a truncation `σ^{≥a}K` rather than
for `K` itself, so that the induction starts at the cut `a` and the property is never needed at
the terms of `K` below `a`.

`hzero` is a genuine separate hypothesis and not a consequence of `hext` and `hiso`: every
distinguished triangle through a zero object has that object among the two vertices the
extension step is allowed to assume, so no instance of `hext` reaches `P` at a zero object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex ComplexShape

namespace DCAG.DerivedCategory.BoundedInduction

open DCAG.StupidTruncation

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- **Induction on a bounded complex through the distinguished triangles of its stupid
filtration.**  A property of objects of `D(A)` invariant under isomorphism, holding at zero
objects, stable under the extension given by a distinguished triangle — from the first and third
vertices to the second — and holding at each term of a bounded complex `K` placed in its own
degree, holds at `K`.

This is `property_of_bounded_complex` with the extension hypothesis stated for the triangle that
`DerivedCategory.triangleOfSES` attaches to a short exact sequence of complexes rather than for
the sequence itself; the filtration steps realise it as `stupidTruncGETriangle`. -/
theorem property_of_bounded_complex_of_distTriang (P : DerivedCategory A → Prop)
    (hiso : ∀ {X Y : DerivedCategory A}, (X ≅ Y) → P X → P Y)
    (hzero : ∀ X : DerivedCategory A, IsZero X → P X)
    (hext : ∀ T : Triangle (DerivedCategory A), T ∈ distTriang (DerivedCategory A) →
      P T.obj₁ → P T.obj₃ → P T.obj₂)
    (K : CochainComplex A ℤ) (hK : {i : ℤ | ¬ IsZero (K.X i)}.Finite)
    (hsingle : ∀ i, P ((DerivedCategory.singleFunctor A i).obj (K.X i))) :
    P (DerivedCategory.Q.obj K) :=
  property_of_bounded_complex P hiso hzero
    (fun _ hS h₁ h₃ => hext _ (DerivedCategory.triangleOfSES_distinguished hS) h₁ h₃) K hK
    hsingle

end DCAG.DerivedCategory.BoundedInduction

end
