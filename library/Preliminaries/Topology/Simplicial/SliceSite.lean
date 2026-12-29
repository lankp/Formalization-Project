/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Simplicial/SliceSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Topology.Category.TopCat.Opens
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# The slice of the total site of a simplicial space

For a simplicial topological space `Y` the total site of Stacks 09VL is
`DCAG.Topology.Simplicial.SimplicialOpen Y`. Its slice at an object `(n, W)` is *not* the site
of opens of `W`: an object of the slice is a simplex map `φ : m ⟶ n` together with an open of
`(Y φ)⁻¹W`, so the slice is the total site of the diagram of spaces over `(n, W)`, indexed by the
category of simplicial degrees over `n`.

This file transports the comparison of
`DCAG.Topology.Simplicial.DiagramOpen.sliceEquivalence` to that site. The transport is along
the identification of the total site of a simplicial space with the total site of the diagram it
is — the same objects and the same arrows, under different names — which is an equivalence of
sites, and along the induced equivalence of slices.

## Main results

* `CategoryTheory.Functor.overPost_isDenseSubsite`: an equivalence of sites induces one on the
  slices at corresponding objects.

## Implementation notes

`SimplicialOpen` and `DiagramOpen` are two structures with the same fields, so the comparison
functors are the identity on data and the unit and counit are `Iso.refl`; the content of
`toDiagramOpen_isDenseSubsite` is that the two covering notions agree, which both pointwise
characterizations reduce to a statement with no content. The reason the comparison is needed at
all is that `SimplicialOpen` is the structure the development's simplicial sites are built on and
`DiagramOpen` is the one that admits the over-diagram, whose index category is a slice of the
simplex category rather than the simplex category itself.

The slice comparison is the composite of the equivalence of slices induced by that
identification with the generic slice comparison. Its `IsDenseSubsite` instance is assembled
from cocontinuity of the two factors in both directions rather than from
`functorPushforward_mem_iff` of the two: the sieve pushed forward along a composite is only
*propositionally* equal to the iterated pushforward, and rewriting by that equality is not
type-correct, the covering sieves of the two readings living over objects that are equal only
definitionally. Cocontinuity composes with no such obstruction, and
`CategoryTheory.Equivalence.isDenseSubsite_functor_of_isCocontinuous` turns cocontinuity in both
directions back into an equivalence of sites.

## References

* [Stacks Project, Tag 09VL](https://stacks.math.columbia.edu/tag/09VL)
* [Stacks Project, Tag 00XZ](https://stacks.math.columbia.edu/tag/00XZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v w v₁ u₁ v₂ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- **An equivalence of sites induces an equivalence of slices.** For a functor `F` that is an
equivalence of sites, the induced functor on slices at `Z` and `F.obj Z` is an equivalence of the
slice sites. -/
instance overPost_isDenseSubsite (F : C ⥤ D) [F.IsDenseSubsite J K] [F.IsEquivalence]
    (Z : C) : (Over.post (X := Z) F).IsDenseSubsite (J.over Z) (K.over (F.obj Z)) where
  functorPushforward_mem_iff {V S} := by
    rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_functorPushforward_post]
    exact F.functorPushforward_mem_iff J K

/-- For an equivalence `e` whose functor is an equivalence of sites, the functor of the induced
equivalence of slices at `Z` and `e.functor.obj Z` is an equivalence of the slice sites. -/
instance overPostEquiv_functor_isDenseSubsite (e : C ≌ D) [e.functor.IsDenseSubsite J K]
    (Z : C) :
    (Over.postEquiv (X := Z) e).functor.IsDenseSubsite (J.over Z)
      (K.over (e.functor.obj Z)) :=
  overPost_isDenseSubsite J K e.functor Z

/-- The inverse of `(Over.postEquiv e).symm`, which is the functor of `Over.postEquiv e`, is an
equivalence of the slice sites. -/
instance (e : C ≌ D) [e.functor.IsDenseSubsite J K] (Z : C) :
    (Over.postEquiv (X := Z) e).symm.inverse.IsDenseSubsite (J.over Z)
      (K.over (e.functor.obj Z)) :=
  inferInstanceAs ((Over.postEquiv (X := Z) e).functor.IsDenseSubsite ..)

/-- **An equivalence of sites induces an equivalence of slices, inverse direction.** -/
instance overPostEquiv_inverse_isDenseSubsite (e : C ≌ D) [e.functor.IsDenseSubsite J K]
    (Z : C) :
    (Over.postEquiv (X := Z) e).inverse.IsDenseSubsite (K.over (e.functor.obj Z)) (J.over Z) :=
  inferInstanceAs ((Over.postEquiv (X := Z) e).symm.functor.IsDenseSubsite ..)

end CategoryTheory.Functor

end
