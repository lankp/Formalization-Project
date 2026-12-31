/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposModuleAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous

/-!
# Pullback and pushforward of sheaves of modules along a functor of sites

## Main definitions

* `DCAG.Sheaves.ModuleAdjunction.extendScalars`: extension of scalars, the pullback along the
  identity functor.
* `DCAG.Sheaves.ModuleAdjunction.extendRestrictScalarsAdjunction`: it is left adjoint to restriction
  of scalars.

## Main results

* `DCAG.Sheaves.ModuleAdjunction.pushforward_isRightAdjoint`: the pushforward of sheaves of modules
  along a continuous functor has a left adjoint.

## References

* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public section

open CategoryTheory

universe u

namespace DCAG.Sheaves.ModuleAdjunction

section Sites

variable {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)

/-- Pushforward of presheaves of modules along a morphism of presheaves of rings over a
functor of small categories always has a left adjoint: its partial left adjoint is defined
on every object. -/
instance presheafPushforward_isRightAdjoint :
    (PresheafOfModules.pushforward.{u} φ.hom).IsRightAdjoint :=
  Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
    (PresheafOfModules.pullbackObjIsDefined_eq_top φ.hom)

variable [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Pushforward of sheaves of modules along a continuous functor of small sites and a
morphism of sheaves of rings always has a left adjoint. -/
instance pushforward_isRightAdjoint :
    (SheafOfModules.pushforward.{u} φ).IsRightAdjoint :=
  inferInstance

end Sites

section ChangeOfRings

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  {R₁ R₂ : Sheaf J RingCat.{u}}

/-- A morphism of sheaves of rings on a fixed site, read as a structure map over the
identity functor of that site. -/
def changeOfRingsStructureMap (α : R₁ ⟶ R₂) :
    R₁ ⟶ ((𝟭 C).sheafPushforwardContinuous RingCat.{u} J J).obj R₂ :=
  α

variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Extension of scalars along a morphism `α : R₁ ⟶ R₂` of sheaves of rings on a fixed
site, defined as the left adjoint of restriction of scalars along `α`. -/
@[stacks 0088 "the change of rings functor `Mod(O₁) ⥤ Mod(O₂)`"]
noncomputable def extendScalars (α : R₁ ⟶ R₂) :
    SheafOfModules.{u} R₁ ⥤ SheafOfModules.{u} R₂ :=
  SheafOfModules.pullback.{u} (changeOfRingsStructureMap α)

/-- Change of rings for sheaves of modules on a fixed site: extension of scalars along a
morphism of sheaves of rings is left adjoint to restriction of scalars along it. -/
noncomputable def extendRestrictScalarsAdjunction (α : R₁ ⟶ R₂) :
    extendScalars α ⊣ SheafOfModules.restrictScalars.{u} α :=
  SheafOfModules.pullbackPushforwardAdjunction.{u} (changeOfRingsStructureMap α)

end ChangeOfRings

end DCAG.Sheaves.ModuleAdjunction
