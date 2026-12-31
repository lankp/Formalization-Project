/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/TensorRightSplitExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.TensorRightSplitUniverse

/-!
# The tensor product of presheaves of modules preserves colimits

The universe of the modules contains that of the ring, and need not equal it.

## Main results

* `DCAG.preservesColimitsOfSize_tensorRight_split`: the functor `- ⊗ F` preserves colimits.
* `DCAG.preservesFiniteColimits_tensorRight_split`: the functor `- ⊗ F` preserves finite colimits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TensorProduct

universe v u w t

namespace DCAG

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- The functor `- ⊗ F` on presheaves of modules preserves colimits. -/
instance preservesColimitsOfSize_tensorRight_split
    (F : PresheafOfModules.{max t w} (ringPresheaf O)) :
    PreservesColimitsOfSize.{max t w, max t w}
      (presheafTensorRight F : PresheafOfModules.{max t w} (ringPresheaf O) ⥤ _) where
  preservesColimitsOfShape := ⟨⟨fun hc ↦ ⟨by
    refine PresheafOfModules.evaluationJointlyReflectsColimits _ _ (fun X ↦ ?_)
    exact isColimitOfPreserves (ModuleCat.tensorRightSplit
      (show ModuleCat.{max t w} ((ringPresheaf O).obj X) from F.obj X))
      (isColimitOfPreserves (PresheafOfModules.evaluation _ X) hc)⟩⟩⟩

/-- The functor `- ⊗ F` on presheaves of modules preserves finite colimits. -/
instance preservesFiniteColimits_tensorRight_split
    (F : PresheafOfModules.{max t w} (ringPresheaf O)) :
    PreservesFiniteColimits
      (presheafTensorRight F : PresheafOfModules.{max t w} (ringPresheaf O) ⥤ _) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

end DCAG
