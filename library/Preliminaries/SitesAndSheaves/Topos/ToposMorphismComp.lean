/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Topos/ToposMorphismComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Special cocontinuous functors

## Main definitions

* `IsSpecialCocontinuous`: a functor between sites is special cocontinuous.

## References

* [Stacks Project, Tag 03CG](https://stacks.math.columbia.edu/tag/03CG)
-/

@[expose] public section

open CategoryTheory

/-- A functor between sites is special cocontinuous if it is cocontinuous and makes its source a
dense subsite of its target. -/
@[stacks 03CG]
def IsSpecialCocontinuous {C : Type*} [Category C] {D : Type*} [Category D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ D) : Prop :=
  Functor.IsCocontinuous u J K ∧ u.IsDenseSubsite J K
