/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/SlicePost/Continuous.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Preliminaries.SitesAndSheaves.Localization.SlicePostContinuous

/-!
# Slice functors that preserve limits

Let `u : C ⥤ D` be a functor, `V` an object of `C` and `Over.post u : C/V ⥤ D/u(V)` the induced
functor.

## Main results

* `CategoryTheory.Limits.preservesLimitsOfShape_overPost_of_isConnected`: `Over.post u` preserves
  the connected limits that `u` preserves.
* `CategoryTheory.representablyFlat_overPost`: `Over.post u` is representably flat if `C` has
  finite limits and `u` is left exact.
* `CategoryTheory.Functor.instIsContinuousOverPost`: `Over.post u` is continuous if `u` is.

## References

* [Stacks Project, Tag 03EF](https://stacks.math.columbia.edu/tag/03EF)
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory

universe w w' v u v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

namespace Limits

/-- If `C` has limits of a connected shape and `F : C ⥤ D` preserves them, then so does
`Over.post F : C/X ⥤ D/F(X)`. -/
instance preservesLimitsOfShape_overPost_of_isConnected {J' : Type w} [Category.{w'} J']
    [IsConnected J'] [HasLimitsOfShape J' C] {X : C} (F : C ⥤ D)
    [PreservesLimitsOfShape J' F] : PreservesLimitsOfShape J' (Over.post (X := X) F) := by
  constructor
  intro G
  have : PreservesLimit G (Over.post (X := X) F ⋙ Over.forget (F.obj X)) := by
    rw [Over.post_forget_eq_forget_comp]
    infer_instance
  exact preservesLimit_of_reflects_of_preserves _ (Over.forget (F.obj X))

end Limits

variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- If `C` has finite limits and `u : C ⥤ D` is left exact, then `Over.post u : C/V ⥤ D/u(V)` is
representably flat. -/
instance representablyFlat_overPost [HasFiniteLimits C] (u : C ⥤ D) [PreservesFiniteLimits u]
    (V : C) : RepresentablyFlat (Over.post (X := V) u) :=
  haveI : HasFiniteLimits (Over V) := inferInstance
  flat_of_preservesFiniteLimits _

namespace Functor

/-- If `u : C ⥤ D` is continuous, then `Over.post u : C/V ⥤ D/u(V)` is continuous. -/
@[stacks 03EF "continuity"]
instance instIsContinuousOverPost (u : C ⥤ D) [u.IsContinuous J K] (V : C) :
    (Over.post (X := V) u).IsContinuous (J.over V) (K.over (u.obj V)) :=
  isContinuous_overPost J K u V

end Functor

end CategoryTheory
