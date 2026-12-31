/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Simplicial/SliceSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Over

/-!
# Equivalences of sites and slices

## Main results

* `CategoryTheory.Functor.overPost_isDenseSubsite`: an equivalence of sites induces an equivalence
  of the sites over an object `Z` and over its image.

## References

* [Stacks Project, Tag 00XZ](https://stacks.math.columbia.edu/tag/00XZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v w v₁ u₁ v₂ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- An equivalence of sites `F` induces an equivalence of the sites over `Z` and over `F.obj Z`. -/
instance overPost_isDenseSubsite (F : C ⥤ D) [F.IsDenseSubsite J K] [F.IsEquivalence]
    (Z : C) : (Over.post (X := Z) F).IsDenseSubsite (J.over Z) (K.over (F.obj Z)) where
  functorPushforward_mem_iff {V S} := by
    rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_functorPushforward_post]
    exact F.functorPushforward_mem_iff J K

/-- The equivalence of slices at `Z` that an equivalence `e` of sites induces is an equivalence of
sites. -/
instance overPostEquiv_functor_isDenseSubsite (e : C ≌ D) [e.functor.IsDenseSubsite J K]
    (Z : C) :
    (Over.postEquiv (X := Z) e).functor.IsDenseSubsite (J.over Z)
      (K.over (e.functor.obj Z)) :=
  overPost_isDenseSubsite J K e.functor Z

/-- The inverse of `(Over.postEquiv e).symm` is an equivalence of the slice sites. -/
instance (e : C ≌ D) [e.functor.IsDenseSubsite J K] (Z : C) :
    (Over.postEquiv (X := Z) e).symm.inverse.IsDenseSubsite (J.over Z)
      (K.over (e.functor.obj Z)) :=
  inferInstanceAs ((Over.postEquiv (X := Z) e).functor.IsDenseSubsite ..)

/-- The inverse of the equivalence of slices at `Z` is an equivalence of sites. -/
instance overPostEquiv_inverse_isDenseSubsite (e : C ≌ D) [e.functor.IsDenseSubsite J K]
    (Z : C) :
    (Over.postEquiv (X := Z) e).inverse.IsDenseSubsite (K.over (e.functor.obj Z)) (J.over Z) :=
  inferInstanceAs ((Over.postEquiv (X := Z) e).symm.functor.IsDenseSubsite ..)

end CategoryTheory.Functor
