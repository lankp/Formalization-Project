/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UliftTensorSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.UliftTensorPresheaf
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite

/-!
# The lift of sheaves of modules to a larger universe and tensor products

## Main definitions

* `DCAG.SheafOfModules.UliftTensor.uliftTensorSheafIso`: the lift of a tensor product of sheaves of
  modules is the tensor product of the lifts.

## References

* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w t z

namespace DCAG.SheafOfModules.UliftTensor

section SealedUnit

open DCAG.SheafOfModules.Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{w})
  [J.WEqualsLocallyBijective AddCommGrpCat.{z}] [HasWeakSheafify J AddCommGrpCat.{z}]

/-- The unit of sheafification is locally injective. -/
lemma isLocallyInjective_sheafificationForgetAdjunction_unit_app
    (P : PresheafOfModules.{z} (ringSheaf R).obj) :
    PresheafOfModules.IsLocallyInjective J
      ((sheafificationForgetAdjunction R).unit.app P) := by
  rw [sheafificationForgetAdjunction_unit_app, PresheafOfModules.IsLocallyInjective,
    Functor.map_comp]
  infer_instance

/-- The unit of sheafification is locally surjective. -/
lemma isLocallySurjective_sheafificationForgetAdjunction_unit_app
    (P : PresheafOfModules.{z} (ringSheaf R).obj) :
    PresheafOfModules.IsLocallySurjective J
      ((sheafificationForgetAdjunction R).unit.app P) := by
  rw [sheafificationForgetAdjunction_unit_app, PresheafOfModules.IsLocallySurjective,
    Functor.map_comp]
  infer_instance

end SealedUnit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{max t w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max t w}]

open DCAG.SheafOfModules.Tensor in
/-- The lift of a tensor product of sheaves of modules to a larger universe is the tensor product of
the lifts. -/
noncomputable def uliftTensorSheafIso
    (A B : SheafOfModules.{w} (CategoryTheory.Sheaf.toRingCat J Osharp)) :
    SheafOfModules.uliftForPresentation.{u, v, w, w, t}
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} Osharp).obj A).obj B) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max t w, max t w} Osharp).obj
          (SheafOfModules.uliftForPresentation.{u, v, w, w, t} A)).obj
          (SheafOfModules.uliftForPresentation.{u, v, w, w, t} B) :=
  let u₁ := (sheafificationForgetAdjunction.{_, _, _, w} Osharp).unit.app
    (PresheafOfModules.tensorObj A.val B.val)
  let u₂ := (sheafificationForgetAdjunction.{_, _, _, max t w} Osharp).unit.app
    (PresheafOfModules.tensorObj (SheafOfModules.uliftForPresentation.{u, v, w, w, t} A).val
      (SheafOfModules.uliftForPresentation.{u, v, w, w, t} B).val)
  isoOfLocallyBijective (presheafUliftMap.{u, v, w, w, t} u₁) u₂
    (isLocallyInjective_presheafUliftMap.{u, v, w, w, t} (J := J) u₁
      (isLocallyInjective_sheafificationForgetAdjunction_unit_app Osharp
        (PresheafOfModules.tensorObj A.val B.val)))
    (isLocallySurjective_presheafUliftMap.{u, v, w, w, t} (J := J) u₁
      (isLocallySurjective_sheafificationForgetAdjunction_unit_app Osharp
        (PresheafOfModules.tensorObj A.val B.val)))
    (isLocallyInjective_sheafificationForgetAdjunction_unit_app Osharp _)
    (isLocallySurjective_sheafificationForgetAdjunction_unit_app Osharp _)
    (presheafUliftTensorIso.{u, v, w, w, w, t} A.val B.val)

end DCAG.SheafOfModules.UliftTensor

end
