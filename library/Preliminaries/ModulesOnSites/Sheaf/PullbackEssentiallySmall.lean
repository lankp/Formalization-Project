/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Adjunction.Lifting.Left
public import Preliminaries.ModulesOnSites.Presheaf.PullbackEssentiallySmallUnivLE

/-!
# The pushforward of sheaves of modules on an essentially small site has a left adjoint

Let `F : C ⥤ D` be a functor from an essentially small site to a locally small one.

## Main results

* `PresheafOfModules.isRightAdjoint_pushforward_of_essentiallySmall_univLE`: the pushforward of
  presheaves of modules along `F` has a left adjoint.
* `SheafOfModules.pushforward_isRightAdjoint_of_essentiallySmall_univLE`: the same for sheaves of
  modules.

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public noncomputable section

universe v v₁ v₂ u₁ u₂ r

open CategoryTheory CategoryTheory.Limits

namespace PresheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [EssentiallySmall.{v} C] [LocallySmall.{v} D]
  {F : C ⥤ D} {R : Dᵒᵖ ⥤ RingCat.{v}} {S : Cᵒᵖ ⥤ RingCat.{v}} (φ : S ⟶ F.op ⋙ R)

/-- The pushforward of presheaves of modules has a left adjoint if the source is essentially small
and the target locally small. -/
@[stacks 03D6 "part (2), presheaves of modules over an essentially small site"]
instance isRightAdjoint_pushforward_of_essentiallySmall :
    (pushforward.{v} φ).IsRightAdjoint := by
  have h : ∀ M, RegularEpi ((freeAdjunction S).counit.app M) := fun _ ↦ regularEpiOfEpi _
  let _ : ∀ P : Cᵒᵖ ⥤ Type v, F.op.HasPointwiseLeftKanExtension P := fun _ Y ↦ by
    let _ := hasColimitsOfShape_of_essentiallySmall.{v} (CostructuredArrow F.op Y) (Type v)
    infer_instance
  let _ := (F.op.lanAdjunction (Type v)).isRightAdjoint
  let _ := (freeAdjunction R).isRightAdjoint
  have _ : (pushforward.{v} φ ⋙ (toPresheaf S ⋙
      (Functor.whiskeringRight _ _ _).obj (forget Ab))).IsRightAdjoint :=
    Functor.isRightAdjoint_of_iso (Iso.refl
      ((toPresheaf R ⋙ (Functor.whiskeringRight _ _ _).obj (forget Ab)) ⋙
        (Functor.whiskeringLeft _ _ (Type v)).obj F.op))
  exact isRightAdjoint_triangle_lift _ (freeAdjunction S) h

section UnivLE

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [EssentiallySmall.{v} C] [LocallySmall.{v} D]
  {F : C ⥤ D} {R : Dᵒᵖ ⥤ RingCat.{r}} {S : Cᵒᵖ ⥤ RingCat.{r}}
  [∀ X, Small.{v} (R.obj X)] [∀ X, Small.{v} (S.obj X)] (φ : S ⟶ F.op ⋙ R)

/-- The pushforward of presheaves of modules has a left adjoint if the source is essentially small
and the target locally small, with the rings in an independent universe. -/
instance isRightAdjoint_pushforward_of_essentiallySmall_univLE :
    (pushforward.{v} φ).IsRightAdjoint :=
  Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
    (pullbackObjIsDefined_eq_top_of_family.{v} φ
      (ι := fun U : SmallModel C ↦ (equivSmallModel C).inverse.obj U)
      (hι := fun X ↦ ⟨(equivSmallModel C).functor.obj X,
        ⟨((equivSmallModel C).unitIso.app X).symm⟩⟩))

end UnivLE

end PresheafOfModules

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [EssentiallySmall.{v} C] [LocallySmall.{v} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  [Functor.IsContinuous F J K] {R : Sheaf K RingCat.{v}} {S : Sheaf J RingCat.{v}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{v} J K).obj R)
  [HasWeakSheafify K AddCommGrpCat.{v}] [K.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- The pushforward of the presheaves of modules of sheaves of modules has a left adjoint. -/
instance presheafPushforward_isRightAdjoint_of_essentiallySmall :
    (PresheafOfModules.pushforward.{v} φ.hom).IsRightAdjoint :=
  PresheafOfModules.isRightAdjoint_pushforward_of_essentiallySmall.{v} φ.hom

/-- The pushforward of sheaves of modules has a left adjoint if the source is essentially small and
the target locally small. -/
@[stacks 03D6 "part (2), sheaves of modules over an essentially small site"]
instance pushforward_isRightAdjoint_of_essentiallySmall :
    (pushforward.{v} φ).IsRightAdjoint :=
  (PullbackConstruction.adjunction.{v} φ).isRightAdjoint

section UnivLE

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [EssentiallySmall.{v} C] [LocallySmall.{v} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  [Functor.IsContinuous F J K] {R : Sheaf K RingCat.{r}} {S : Sheaf J RingCat.{r}} [UnivLE.{r, v}]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{r} J K).obj R)
  [HasWeakSheafify K AddCommGrpCat.{v}] [K.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- The pushforward of the presheaves of modules of sheaves of modules has a left adjoint, with the
rings in an independent universe. -/
instance presheafPushforward_isRightAdjoint_of_essentiallySmall_univLE :
    (PresheafOfModules.pushforward.{v} φ.hom).IsRightAdjoint :=
  PresheafOfModules.isRightAdjoint_pushforward_of_essentiallySmall_univLE.{v} φ.hom

/-- The pushforward of sheaves of modules has a left adjoint if the source is essentially small and
the target locally small, with the rings in an independent universe. -/
instance pushforward_isRightAdjoint_of_essentiallySmall_univLE :
    (pushforward.{v} φ).IsRightAdjoint :=
  (PullbackConstruction.adjunction.{v} φ).isRightAdjoint

end UnivLE

end SheafOfModules

end
