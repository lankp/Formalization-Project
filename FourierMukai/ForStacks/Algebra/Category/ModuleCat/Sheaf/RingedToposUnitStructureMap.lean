/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposUnitStructureMap
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EvaluationConservative

/-!
# The structure map of a morphism of ringed topoi whose direct image is a unit module

Let `f` be a morphism of ringed topoi from `(X, 𝒪_X)` to `(Y, 𝒪_Y)`.  If `f_*𝒪_X` is isomorphic to
`𝒪_Y` as an `𝒪_Y`-module, by any isomorphism, then the structure map `𝒪_Y ⟶ f_*𝒪_X` is an
isomorphism.

## Main results

* `AlgebraicGeometry.RingedToposHom.isIso_unitStructureMap_of_iso`: the statement above.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.RingedToposHom

universe v u w v' u' w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]

/-- If there is an isomorphism `𝒪_Y ≅ f_*𝒪_X` of `𝒪_Y`-modules, then the structure map
`𝒪_Y ⟶ f_*𝒪_X` is an isomorphism.  On sections, an algebra that is a free module of rank one is the
base ring, Mathlib's `bijective_algebraMap_of_linearMap`. -/
theorem isIso_unitStructureMap_of_iso (f : RingedToposHom X Y)
    (e : SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O) ≅
      (pushforwardModules f).obj
        (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))) :
    IsIso (unitStructureMap f) := by
  refine Stacks.SheafOfModulesEvaluation.isIso_of_forall_isIso_evaluation _ _ fun U ↦ ?_
  let _ := (f.fSharp.hom.app U).hom.toAlgebra
  let b : Y.O.obj.obj U →ₗ[Y.O.obj.obj U]
      ((Stacks.Sheaves.ToposPushforward.pushforwardCommRingFunctor f.toToposHom).obj
        X.O).obj.obj U :=
    { toFun := e.hom.val.app U
      map_add' := (e.hom.val.app U).hom.map_add
      map_smul' := (e.hom.val.app U).hom.map_smul }
  have he : IsIso ((SheafOfModules.evaluation _ U).map e.hom) := inferInstance
  have hb : Function.Bijective b := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation _ U).map e.hom)
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  have h := bijective_algebraMap_of_linearMap b hb
  have key := unitStructureMap_val_app f U
  exact ⟨fun x y hxy ↦ h.1 ((key x).symm.trans (hxy.trans (key y))),
    fun y ↦ (h.2 y).imp fun a ha ↦ (key a).trans ha⟩

end AlgebraicGeometry.RingedToposHom
