/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZero.lean and
StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroFreeModuleUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Preliminaries.ModulesOnSites.Presheaf.SliceAdjunctions
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Extension by zero of sheaves of modules from a slice site

Let `O` be a sheaf of rings on a site `C` with morphisms in `Type v`, and `U : C`. The restriction
`j_U^*` of sheaves of `O`-modules to the slice site over `U` has a left adjoint `j_{U!}`, the
extension by zero.

## Main definitions

* `SheafOfModules.extensionByZero`: the functor `j_{U!}`.
* `SheafOfModules.extensionByZeroAdjunction`: the adjunction `j_{U!} ⊣ j_U^*`.

## Main results

* `SheafOfModules.overFunctor_isRightAdjoint_of_univLE`: restriction to the slice site is a right
  adjoint for modules in every universe `a` with `UnivLE.{v, a}`.

## Implementation notes

Mathlib's `PresheafOfModules.instIsRightAdjointPushforward` needs a small category, so the
presheaf-level adjoint comes from `DCAG.Sites.OverModules.extensionFunctorAdjunction`.

## References

* [Stacks Project, Tag 03EJ](https://stacks.math.columbia.edu/tag/03EJ)
* [Stacks Project, Tag 03EW](https://stacks.math.columbia.edu/tag/03EW)
-/

@[expose] public section

universe a m w v u

open CategoryTheory CategoryTheory.Limits

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C]

/-- The pushforward along `Over.forget U` and the identity of the restricted presheaf of rings is
`pushforward₀`. -/
noncomputable def pushforwardIdIso (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) :
    pushforward.{a} (F := Over.forget U)
        (R := O) (S := (Over.forget U).op ⋙ O) (𝟙 ((Over.forget U).op ⋙ O)) ≅
      pushforward₀.{a} (Over.forget U) O :=
  Iso.refl _

/-- Restriction of presheaves of modules to the slice over `U` is a right adjoint. -/
instance pushforwardId_isRightAdjoint_of_univLE [UnivLE.{v, a}]
    (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) :
    (pushforward.{a} (F := Over.forget U)
      (R := O) (S := (Over.forget U).op ⋙ O)
      (𝟙 ((Over.forget U).op ⋙ O))).IsRightAdjoint :=
  letI : (pushforward₀.{a} (Over.forget U) O).IsRightAdjoint :=
    (DCAG.Sites.OverModules.extensionFunctorAdjunction.{v, u, w, a} O U).isRightAdjoint
  Functor.isRightAdjoint_of_iso (pushforwardIdIso.{a, w, v, u} O U).symm

end PresheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section

variable [HasWeakSheafify J AddCommGrpCat.{a}] [J.WEqualsLocallyBijective AddCommGrpCat.{a}]

/-- Restriction of presheaves of modules over the underlying presheaf of `O` is a right adjoint. -/
instance presheafOverRestriction_of_univLE [UnivLE.{v, a}]
    (O : Sheaf J RingCat.{w}) (U : C) :
    (PresheafOfModules.pushforward.{a} (F := Over.forget U)
      (𝟙 (O.over U) : O.over U ⟶ O.over U).hom).IsRightAdjoint :=
  PresheafOfModules.pushforwardId_isRightAdjoint_of_univLE.{a, w, v, u} O.obj U

/-- Restriction of sheaves of modules to the slice site over `U`, as a pushforward, is a right
adjoint. -/
instance sheafOverRestriction_of_univLE [UnivLE.{v, a}] (O : Sheaf J RingCat.{w}) (U : C) :
    (pushforward.{a} (F := Over.forget U)
      (𝟙 (O.over U) : O.over U ⟶ O.over U)).IsRightAdjoint :=
  have := presheafOverRestriction_of_univLE.{a, w, v, u} O U
  (PullbackConstruction.adjunction.{a} (F := Over.forget U)
    (𝟙 (O.over U))).isRightAdjoint

/-- Restriction of sheaves of modules to the slice site over `U` is a right adjoint. -/
instance overFunctor_isRightAdjoint_of_univLE [UnivLE.{v, a}]
    (O : Sheaf J RingCat.{w}) (U : C) :
    (overFunctor.{a} O U).IsRightAdjoint :=
  sheafOverRestriction_of_univLE.{a, w, v, u} O U

end

variable [HasWeakSheafify J AddCommGrpCat.{max u v m}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v m}]

/-- The extension by zero `j_{U!}` of sheaves of modules from the slice site over `U`, the left
adjoint of restriction. -/
@[sga "2 VI 1.4" "Z open", sga "4 IV 11.3.1", sga "4 IV 11.3.3" "partial"]
noncomputable def extensionByZero (O : Sheaf J RingCat.{w}) (U : C) :
    SheafOfModules.{max u v m} (O.over U) ⥤ SheafOfModules.{max u v m} O :=
  have : UnivLE.{v, max u v m} := univLE_of_max.{v, max u v m}
  have := sheafOverRestriction_of_univLE.{max u v m, w, v, u} O U
  pullback.{max u v m} (F := Over.forget U) (𝟙 (O.over U))

/-- The adjunction `j_{U!} ⊣ j_U^*`. -/
@[sga "4 IV 14.2" "more general"]
noncomputable def extensionByZeroAdjunction (O : Sheaf J RingCat.{w}) (U : C) :
    extensionByZero.{m, w, v, u} O U ⊣ overFunctor.{max u v m} O U :=
  have : UnivLE.{v, max u v m} := univLE_of_max.{v, max u v m}
  have := sheafOverRestriction_of_univLE.{max u v m, w, v, u} O U
  pullbackPushforwardAdjunction.{max u v m} (F := Over.forget U) (𝟙 (O.over U))

/-- The functor `j_{U!}` is a left adjoint. -/
instance extensionByZero_isLeftAdjoint (O : Sheaf J RingCat.{w}) (U : C) :
    (extensionByZero.{m, w, v, u} O U).IsLeftAdjoint :=
  (extensionByZeroAdjunction.{m, w, v, u} O U).isLeftAdjoint

end SheafOfModules

end
