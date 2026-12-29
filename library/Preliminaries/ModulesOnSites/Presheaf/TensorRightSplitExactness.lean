/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/TensorRightSplitExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.RingTheory.Flat.Basic
public import Preliminaries.ModulesOnSites.TensorRightSplitUniverse
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness

/-!
# Exactness of the objectwise tensor product of presheaves of modules, at split universes

`DCAG.presheafTensorRight`, the objectwise tensor product of presheaves of modules, is
already universe-polymorphic: it sends `PresheafOfModules.{z₁} (ringPresheaf O)`
to `PresheafOfModules.{max z₁ z} (ringPresheaf O)` with the ring universe `w`
independent of both. Its *exactness* properties, however, were available only at
module universe `w`, because the sectionwise argument went through
`MonoidalCategory (ModuleCat.{m} R)`, which Mathlib states only for a ring
carrier `R : Type m`.

This file reruns that sectionwise argument through
`ModuleCat.tensorRightSplit`, where the ring universe and the module universe are
independent, and so obtains both halves at module universe `max t w` over a ring
presheaf in `CommRingCat.{w}`.

## Main results

* `DCAG.preservesColimitsOfSize_tensorRight_split`: tensoring presheaves of
  modules on the right preserves all colimits, at module universe `max t w`.

## Implementation notes

Both proofs are the ones in
`library/Preliminaries/ModulesOnSites/Sheaf/SheafFlatCover.lean` with
`MonoidalCategory.tensorRight` replaced by `ModuleCat.tensorRightSplit`. The
replacement is defeq on objects and on morphisms — `LinearMap.rTensor M f` is by
definition `TensorProduct.map f LinearMap.id`, which is what `DCAG.presheafTensorRight`
uses — so the colimit and limit cones produced by the sectionwise functor are
literally the ones the goal asks for, exactly as before. What changes is only
which instance supplies the preservation: the tensor-hom adjunction and
`Module.Flat.rTensor_exact` at split universes rather than Mathlib's monoidal
closed structure and `Module.Flat.iff_preservesFiniteLimits_tensorRight`.

At `t := w` these specialise to `DCAG.preservesColimitsOfSize_tensorRight` and
`DCAG.preservesFiniteLimits_tensorRight_of_flat_obj`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TensorProduct

universe v u w t

namespace DCAG

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- **Tensoring presheaves of modules on the right preserves colimits**, with the
module universe `max t w` independent of the ring universe `w`. Colimits of
presheaves of modules are computed sectionwise, and sectionwise this is
`ModuleCat.tensorRightSplit`, a left adjoint. -/
instance preservesColimitsOfSize_tensorRight_split
    (F : PresheafOfModules.{max t w} (ringPresheaf O)) :
    PreservesColimitsOfSize.{max t w, max t w}
      (presheafTensorRight F : PresheafOfModules.{max t w} (ringPresheaf O) ⥤ _) where
  preservesColimitsOfShape := ⟨⟨fun hc ↦ ⟨by
    refine PresheafOfModules.evaluationJointlyReflectsColimits _ _ (fun X ↦ ?_)
    exact isColimitOfPreserves (ModuleCat.tensorRightSplit
      (show ModuleCat.{max t w} ((ringPresheaf O).obj X) from F.obj X))
      (isColimitOfPreserves (PresheafOfModules.evaluation _ X) hc)⟩⟩⟩

/-- Tensoring presheaves of modules on the right preserves finite colimits, with the module
universe `max t w` independent of the ring universe `w`. -/
instance preservesFiniteColimits_tensorRight_split
    (F : PresheafOfModules.{max t w} (ringPresheaf O)) :
    PreservesFiniteColimits
      (presheafTensorRight F : PresheafOfModules.{max t w} (ringPresheaf O) ⥤ _) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

end DCAG
