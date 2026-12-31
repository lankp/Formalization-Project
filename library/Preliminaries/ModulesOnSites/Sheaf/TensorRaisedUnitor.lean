/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorRaisedUnitor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.UliftTensorSheaf

/-!
# The left unitor of the tensor product in a larger universe

The universe of the modules contains that of the rings.

## Main definitions

* `DCAG.SheafOfModules.TensorRaised.unitorIso`: the tensor product of the lifted structure sheaf
  with a sheaf of modules is the sheaf.

## References

* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

open scoped TensorProduct

universe u v w t

namespace DCAG.SheafOfModules.TensorRaised

open DCAG.SheafOfModules.UliftTensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The structure sheaf, lifted to the universe of the modules. -/
noncomputable abbrev liftedUnit (R : Sheaf J CommRingCat.{w}) :
    SheafOfModules.{max t w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) R) :=
  SheafOfModules.uliftForPresentation.{u, v, w, w, t}
    (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) R))

/-- The tensor product of the lifted structure sheaf with a presheaf of modules is the presheaf. -/
noncomputable def presheafUnitorIso (R : Sheaf J CommRingCat.{w})
    (N : PresheafOfModules.{max t w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) R).obj) :
    PresheafOfModules.tensorObj (liftedUnit.{u, v, w, t} R).val N ≅ N :=
  PresheafOfModules.isoMk
    (fun X ↦ ((TensorProduct.congr ULift.moduleEquiv (LinearEquiv.refl _ _)).trans
      (TensorProduct.lid _ _)).toModuleIso)
    (by
      intro X Y f
      refine ModuleCat.tensor_ext fun x y ↦ ?_
      exact (N.map_smul f x.down y).symm)

/-- The tensor product of the lifted structure sheaf with a sheaf of modules is the sheaf. -/
noncomputable def unitorIso [HasWeakSheafify J AddCommGrpCat.{max t w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max t w}] (R : Sheaf J CommRingCat.{w})
    (N : SheafOfModules.{max t w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) R)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max t w, max t w} (R)).obj
      (liftedUnit.{u, v, w, t} R)).obj N ≅ N :=
  isoOfLocallyBijective
    ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction.{_, _, _, max t w} R).unit.app
      (PresheafOfModules.tensorObj (liftedUnit.{u, v, w, t} R).val N.val))
    (𝟙 N.val)
    (isLocallyInjective_sheafificationForgetAdjunction_unit_app R _)
    (isLocallySurjective_sheafificationForgetAdjunction_unit_app R _)
    inferInstance inferInstance
    (presheafUnitorIso.{u, v, w, t} R N.val)

end DCAG.SheafOfModules.TensorRaised

end
