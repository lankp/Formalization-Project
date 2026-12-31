/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/Relocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Limits
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Restriction of sheaves along a continuous functor preserves limits

## Main results

* `CategoryTheory.Functor.preservesFiniteLimits_sheafPushforwardContinuous`: restriction of sheaves
  along a continuous functor of sites preserves finite limits.

## References

* [Stacks Project, Tag 04J4](https://stacks.math.columbia.edu/tag/04J4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe w w' v u v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (F : C ⥤ D)
  [F.IsContinuous J K] (A : Type w') [Category.{w} A]

/-- Restriction of sheaves along a continuous functor of sites commutes with limits of any
shape that the value category admits. -/
noncomputable instance preservesLimitsOfShape_sheafPushforwardContinuous
    (T : Type*) [Category T] [HasLimitsOfShape T A] :
    PreservesLimitsOfShape T (F.sheafPushforwardContinuous A J K) := by
  have : PreservesLimitsOfShape T
      (F.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A) :=
    preservesLimitsOfShape_of_natIso
      (F.sheafPushforwardContinuousCompSheafToPresheafIso A J K).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves
    (F.sheafPushforwardContinuous A J K) (sheafToPresheaf J A)

/-- The restriction of sheaves along a continuous functor of sites preserves finite limits. -/
@[stacks 04J4 "left exactness of relocalization",
  sga "4 III 1.8" "partial",
  sga "4½ Arcata 2.3.3" "more general",
  sga "7 VI 3.1(a)" "partial"]
noncomputable instance preservesFiniteLimits_sheafPushforwardContinuous [HasFiniteLimits A] :
    PreservesFiniteLimits (F.sheafPushforwardContinuous A J K) :=
  ⟨fun T _ _ ↦ preservesLimitsOfShape_sheafPushforwardContinuous J K F A T⟩

end CategoryTheory.Functor

end
