/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackContinuousUnivLE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Preliminaries.ModulesOnSites.Presheaf.PullbackUnivLE

/-!
# The pushforward of sheaves of modules has a left adjoint

The universes of the sites, of the rings and of the modules are independent.

## Main results

* `SheafOfModules.pushforward_isRightAdjoint_of_univLE`: the pushforward along a continuous functor
  of sites has a left adjoint.
* `DCAG.Sites.ExtensionByZero.sheafRestrictionIsRightAdjoint_of_univLE`: the restriction to a slice
  has a left adjoint.

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public noncomputable section

universe v w u w' u' r

open CategoryTheory

namespace SheafOfModules

variable {C : Type u} [Category.{w} C] {D : Type u'} [Category.{w'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  [Functor.IsContinuous F J K]
  {R : Sheaf K RingCat.{r}} {S : Sheaf J RingCat.{r}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{r} J K).obj R)
  [UnivLE.{r, v}] [UnivLE.{w, v}] [UnivLE.{w', v}] [UnivLE.{u, v}]

/-- The pushforward of presheaves of modules along a continuous functor of sites has a left adjoint.
-/
instance presheafPushforward_isRightAdjoint_of_univLE :
    (PresheafOfModules.pushforward.{v} φ.hom).IsRightAdjoint :=
  PresheafOfModules.isRightAdjoint_pushforward_of_univLE.{v} φ.hom

variable [HasWeakSheafify K AddCommGrpCat.{v}] [K.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- The pushforward of sheaves of modules along a continuous functor of sites has a left adjoint. -/
instance pushforward_isRightAdjoint_of_univLE :
    (SheafOfModules.pushforward.{v} φ).IsRightAdjoint :=
  inferInstance

end SheafOfModules

namespace CategoryTheory

/-- A slice of a small and locally small category is small. -/
instance small_over {C : Type u} [Category.{w} C] (U : C) [Small.{v} C] [LocallySmall.{v} C] :
    Small.{v} (Over U) :=
  small_of_surjective (f := fun p : Σ X : C, (X ⟶ U) ↦ Over.mk p.2)
    (fun A ↦ ⟨⟨A.left, A.hom⟩, rfl⟩)

end CategoryTheory

namespace DCAG.Sites.ExtensionByZero

open CategoryTheory.Limits

variable {C : Type u} [Category.{w} C] (J : GrothendieckTopology C) (R : Sheaf J RingCat.{r})
  (U : C) [UnivLE.{r, v}] [UnivLE.{w, v}] [UnivLE.{u, v}]

/-- The restriction of presheaves of modules to a slice has a left adjoint. -/
instance presheafRestrictionIsRightAdjoint_of_univLE :
    (PresheafOfModules.pushforward.{v} (F := Over.forget U) (R := R.obj)
      (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).IsRightAdjoint :=
  PresheafOfModules.isRightAdjoint_pushforward_of_univLE.{v}
    (F := Over.forget U) (R := R.obj) (S := (R.over U).obj)
    (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom

variable [HasWeakSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- The restriction of sheaves of modules to a slice has a left adjoint, extension by zero. -/
instance sheafRestrictionIsRightAdjoint_of_univLE :
    (SheafOfModules.pushforward.{v} (F := Over.forget U)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).IsRightAdjoint :=
  have := presheafRestrictionIsRightAdjoint_of_univLE.{v} J R U
  (SheafOfModules.PullbackConstruction.adjunction.{v}
    (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).isRightAdjoint

end DCAG.Sites.ExtensionByZero

end
