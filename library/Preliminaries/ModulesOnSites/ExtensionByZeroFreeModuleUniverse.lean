/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroFreeModuleUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.ExtensionByZero

/-!
# Extension by zero at a module universe independent of the object universe

Let `C` be a site, `J` a topology on it, `O` a sheaf of rings on `C` and `U : C`. This file
constructs the extension by zero `j_{U!}`, the left adjoint of restriction
`j_U^* = SheafOfModules.overFunctor O U` to the slice site over `U`, with the universe `a` of
the module sections subject only to `UnivLE.{v, a}`, where `v` is the universe of the morphisms
of `C`.

## Main definitions

* `PresheafOfModules.pushforwardIdIsoFree`: the pushforward along the identity morphism of
  presheaves of rings is `pushforward₀`.

## Main results

* `PresheafOfModules.pushforwardId_isRightAdjoint_of_univLE`: restriction of presheaves of
  modules to the slice over `U`, as the pushforward along the identity morphism of presheaves of
  rings, is a right adjoint.
* `SheafOfModules.presheafOverRestriction_of_univLE`: the same for the presheaf-level pushforward
  along the identity of `O.over U`.
* `SheafOfModules.sheafOverRestriction_of_univLE`: restriction of sheaves of modules to the slice
  site over `U` is a right adjoint.
* `SheafOfModules.overFunctor_isRightAdjoint_of_univLE`: the same for
  `SheafOfModules.overFunctor O U`.

## References

* [Stacks Project, Tag 03EJ](https://stacks.math.columbia.edu/tag/03EJ)
* [Stacks Project, Tag 03EW](https://stacks.math.columbia.edu/tag/03EW)
-/

@[expose] public section

universe a w v u

open CategoryTheory CategoryTheory.Limits

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C]

/-- The isomorphism between the pushforward of presheaves of modules along `Over.forget U` and
the identity morphism of presheaves of rings, and `pushforward₀ (Over.forget U) O`, at module
universe `a`. -/
noncomputable def pushforwardIdIsoFree (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) :
    pushforward.{a} (F := Over.forget U)
        (R := O) (S := (Over.forget U).op ⋙ O) (𝟙 ((Over.forget U).op ⋙ O)) ≅
      pushforward₀.{a} (Over.forget U) O :=
  Iso.refl _

/-- Under `UnivLE.{v, a}`, restriction of presheaves of modules to the slice over `U`, as the
pushforward along `Over.forget U` and the identity morphism of presheaves of rings, is a right
adjoint. -/
instance pushforwardId_isRightAdjoint_of_univLE [UnivLE.{v, a}]
    (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) :
    (pushforward.{a} (F := Over.forget U)
      (R := O) (S := (Over.forget U).op ⋙ O)
      (𝟙 ((Over.forget U).op ⋙ O))).IsRightAdjoint :=
  letI : (pushforward₀.{a} (Over.forget U) O).IsRightAdjoint :=
    (DCAG.Sites.OverModules.extensionFunctorAdjunction.{v, u, w, a} O U).isRightAdjoint
  Functor.isRightAdjoint_of_iso (pushforwardIdIsoFree.{a, w, v, u} O U).symm

end PresheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{a}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}]

/-- Under `UnivLE.{v, a}`, the presheaf-level pushforward along `Over.forget U` and the identity
of `O.over U` is a right adjoint. -/
instance presheafOverRestriction_of_univLE [UnivLE.{v, a}]
    (O : Sheaf J RingCat.{w}) (U : C) :
    (PresheafOfModules.pushforward.{a} (F := Over.forget U)
      (𝟙 (O.over U) : O.over U ⟶ O.over U).hom).IsRightAdjoint :=
  PresheafOfModules.pushforwardId_isRightAdjoint_of_univLE.{a, w, v, u} O.obj U

/-- Under `UnivLE.{v, a}`, restriction of sheaves of modules to the slice site over `U` is a right
adjoint. -/
instance sheafOverRestriction_of_univLE [UnivLE.{v, a}] (O : Sheaf J RingCat.{w}) (U : C) :
    (pushforward.{a} (F := Over.forget U)
      (𝟙 (O.over U) : O.over U ⟶ O.over U)).IsRightAdjoint :=
  have := presheafOverRestriction_of_univLE.{a, w, v, u} O U
  (PullbackConstruction.adjunction.{a} (F := Over.forget U)
    (𝟙 (O.over U))).isRightAdjoint

/-- Under `UnivLE.{v, a}`, `overFunctor O U` is a right adjoint. -/
instance overFunctor_isRightAdjoint_of_univLE [UnivLE.{v, a}]
    (O : Sheaf J RingCat.{w}) (U : C) :
    (overFunctor.{a} O U).IsRightAdjoint :=
  sheafOverRestriction_of_univLE.{a, w, v, u} O U

end SheafOfModules

end
