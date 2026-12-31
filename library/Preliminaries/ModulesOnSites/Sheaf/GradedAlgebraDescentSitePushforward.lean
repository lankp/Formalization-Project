/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraDescentSitePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDescentHom
public import Preliminaries.ModulesOnSites.Sheaf.GradedSitePushforward
public import Preliminaries.ModulesOnSites.Sheaf.GradedSliceRestriction

/-!
# Descent of sheaves of graded algebras commutes with direct images
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe v v' u u' t

namespace DCAG.SheafOfModules.ChangeOfRings

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  [F.IsContinuous J K]
  {S S' : Sheaf J RingCat.{t}} {R R' : Sheaf K RingCat.{t}}
  (α : R ⟶ R') [Presheaf.IsLocallySurjective K α.hom]
  (β : S ⟶ S') [Presheaf.IsLocallySurjective J β.hom]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{t} J K).obj R)
  (φ' : S' ⟶ (F.sheafPushforwardContinuous RingCat.{t} J K).obj R')
  (hsq : φ ≫ (F.sheafPushforwardContinuous RingCat.{t} J K).map α = β ≫ φ')

/-- The image of a section under `ψ : T ⟶ F_* Q`. -/
def pushScalar {T : Sheaf J RingCat.{t}} {Q : Sheaf K RingCat.{t}}
    (ψ : T ⟶ (F.sheafPushforwardContinuous RingCat.{t} J K).obj Q) (V : Cᵒᵖ)
    (b : T.obj.obj V) : Q.obj.obj (op (F.obj V.unop)) :=
  (ψ.hom.app V).hom b

/-- `pushScalar` commutes with restriction. -/
theorem pushScalar_naturality {T : Sheaf J RingCat.{t}} {Q : Sheaf K RingCat.{t}}
    (ψ : T ⟶ (F.sheafPushforwardContinuous RingCat.{t} J K).obj Q) {V : Cᵒᵖ} {W : C}
    (g : W ⟶ V.unop) (b : T.obj.obj V) :
    pushScalar ψ (op W) ((T.obj.map g.op).hom b) =
      (Q.obj.map (F.map g).op).hom (pushScalar ψ V b) :=
  ConcreteCategory.congr_hom (ψ.hom.naturality g.op) b

omit [Presheaf.IsLocallySurjective K α.hom] [Presheaf.IsLocallySurjective J β.hom] in
include hsq in
/-- The square of ring sheaves commutes on sections. -/
theorem hom_app_sq (V : Cᵒᵖ) (b : S.obj.obj V) :
    (α.hom.app (op (F.obj V.unop))).hom (pushScalar φ V b) =
      pushScalar φ' V ((β.hom.app V).hom b) :=
  congrArg (fun ψ : S ⟶ (F.sheafPushforwardContinuous RingCat.{t} J K).obj R' ↦
    (ψ.hom.app V).hom b) hsq

section Module

variable (G : SheafOfModules.{t} R)
  (hG : ∀ (X : Dᵒᵖ) (b : R.obj.obj X), b ∈ RingHom.ker (α.hom.app X).hom →
    ∀ m : G.val.obj X, b • m = 0)

omit [Presheaf.IsLocallySurjective K α.hom] [Presheaf.IsLocallySurjective J β.hom] in
include hsq hG in
/-- If the kernel of `α` annihilates `G`, then the kernel of `β` annihilates its direct image. -/
theorem smul_pushforward_eq_zero (V : Cᵒᵖ) (b : S.obj.obj V)
    (hb : b ∈ RingHom.ker (β.hom.app V).hom)
    (m : ((_root_.SheafOfModules.pushforward.{t} φ).obj G).val.obj V) : b • m = 0 := by
  refine hG (op (F.obj V.unop)) (pushScalar φ V b) ?_ m
  rw [RingHom.mem_ker, hom_app_sq α β φ φ' hsq V b, RingHom.mem_ker.1 hb]
  exact map_zero _

variable
  (hG' : ∀ (V : Cᵒᵖ) (b : S.obj.obj V), b ∈ RingHom.ker (β.hom.app V).hom →
    ∀ m : ((_root_.SheafOfModules.pushforward.{t} φ).obj G).val.obj V, b • m = 0)

include hsq in
/-- The action on the direct image of the descent is that on the descent of the direct image. -/
theorem liftedSMul_sitePushforward (V : Cᵒᵖ) (a : S'.obj.obj V)
    (m : ((_root_.SheafOfModules.pushforward.{t} φ).obj G).val.obj V) :
    liftedSMul α G hG (pushScalar φ' V a) m =
      liftedSMul β ((_root_.SheafOfModules.pushforward.{t} φ).obj G) hG' a m := by
  refine sections_ext ((_root_.SheafOfModules.pushforward.{t} φ).obj G)
    (Presheaf.imageSieve_mem J β.hom a) (fun W g hg ↦ ?_)
  obtain ⟨b, hb⟩ := hg
  have hlift : (α.hom.app (op (F.obj W))).hom (pushScalar φ (op W) b) =
      (R'.obj.map (F.map g).op).hom (pushScalar φ' V a) := by
    rw [hom_app_sq α β φ φ' hsq (op W) b, hb]
    exact pushScalar_naturality φ' g a
  exact (map_liftedSMul α G hG (pushScalar φ' V a) m (F.map g) _ hlift).trans
    (map_liftedSMul β ((_root_.SheafOfModules.pushforward.{t} φ).obj G) hG' a m g b hb).symm

/-- The identity of the presheaf of abelian groups, from the direct image of the descent to the
descent of the direct image. -/
def sitePushforwardLiftedPresheafId :
    ((_root_.SheafOfModules.pushforward.{t} φ').obj (liftedSheaf α G hG)).val.presheaf ⟶
      (liftedSheaf β ((_root_.SheafOfModules.pushforward.{t} φ).obj G) hG').val.presheaf :=
  𝟙 _

include hsq in
/-- The direct image of the descent of a sheaf of modules is the descent of the direct image. -/
def liftedSheafSitePushforwardIso :
    (_root_.SheafOfModules.pushforward.{t} φ').obj (liftedSheaf α G hG) ≅
      liftedSheaf β ((_root_.SheafOfModules.pushforward.{t} φ).obj G) hG' where
  hom := ⟨PresheafOfModules.homMk (sitePushforwardLiftedPresheafId α β φ φ' G hG hG')
    (fun V a m ↦ liftedSMul_sitePushforward α β φ φ' hsq G hG hG' V a m)⟩
  inv := ⟨PresheafOfModules.homMk
    (M₂ := ((_root_.SheafOfModules.pushforward.{t} φ').obj (liftedSheaf α G hG)).val)
    (sitePushforwardLiftedPresheafId α β φ φ' G hG hG')
    (fun V a m ↦ (liftedSMul_sitePushforward α β φ φ' hsq G hG hG' V a m).symm)⟩
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

/-- `liftedSheafSitePushforwardIso` is the identity on sections. -/
@[simp]
theorem liftedSheafSitePushforwardIso_hom_val_app (V : Cᵒᵖ)
    (m : ((_root_.SheafOfModules.pushforward.{t} φ').obj (liftedSheaf α G hG)).val.obj V) :
    (liftedSheafSitePushforwardIso α β φ φ' hsq G hG hG').hom.val.app V m = m :=
  rfl

end Module

end DCAG.SheafOfModules.ChangeOfRings

namespace SheafOfModules.GradedAlgebra

open DCAG.SheafOfModules.ChangeOfRings

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  [F.IsContinuous J K]
  {S S' : Sheaf J RingCat.{t}} {R R' : Sheaf K RingCat.{t}}
  (α : R ⟶ R') [Presheaf.IsLocallySurjective K α.hom]
  (β : S ⟶ S') [Presheaf.IsLocallySurjective J β.hom]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{t} J K).obj R)
  (φ' : S' ⟶ (F.sheafPushforwardContinuous RingCat.{t} J K).obj R')
  (hsq : φ ≫ (F.sheafPushforwardContinuous RingCat.{t} J K).map α = β ≫ φ')
  (A : GradedAlgebra.{t, t} R)
  (hA : ∀ (n : ℤ) (X : Dᵒᵖ) (b : R.obj.obj X), b ∈ RingHom.ker (α.hom.app X).hom →
    ∀ m : (A.piece n).val.obj X, b • m = 0)
  (hA' : ∀ (n : ℤ) (V : Cᵒᵖ) (b : S.obj.obj V), b ∈ RingHom.ker (β.hom.app V).hom →
    ∀ m : ((pushforward φ A).piece n).val.obj V, b • m = 0)

include hsq in
/-- The homomorphism from the direct image of the descent of `A` to the descent of its direct image.
-/
def descendSitePushforwardHom :
    UnitalHom (pushforward φ' (descend α A hA)) (descend β (pushforward φ A) hA') where
  app n := (liftedSheafSitePushforwardIso α β φ φ' hsq (A.piece n) (hA n) (hA' n)).hom
  map_mul _ _ _ _ _ := rfl
  map_one _ := rfl

include hsq in
/-- `descendSitePushforwardHom` is an isomorphism in each degree. -/
instance isIso_descendSitePushforwardHom_app (n : ℤ) :
    IsIso ((descendSitePushforwardHom α β φ φ' hsq A hA hA').app n) :=
  (liftedSheafSitePushforwardIso α β φ φ' hsq (A.piece n) (hA n) (hA' n)).isIso_hom

end SheafOfModules.GradedAlgebra

namespace SheafOfModules.GradedAlgebra

open DCAG.SheafOfModules.ChangeOfRings

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R R' : Sheaf J RingCat.{t}} (α : R ⟶ R') [Presheaf.IsLocallySurjective J α.hom] (U : C)

/-- The restriction of a morphism of sheaves of rings to `U`. -/
abbrev overRingHom : R.over U ⟶ R'.over U :=
  (J.overPullback RingCat.{t} U).map α

/-- The restriction to `U` of a locally surjective morphism is locally surjective. -/
instance isLocallySurjective_overRingHom :
    Presheaf.IsLocallySurjective (J.over U) (overRingHom α U).hom :=
  Presheaf.isLocallySurjective_whisker (J.over U) J (Over.forget U) α.hom

variable (A : GradedAlgebra.{t, t} R)
  (hA : ∀ (n : ℤ) (X : Cᵒᵖ) (b : R.obj.obj X), b ∈ RingHom.ker (α.hom.app X).hom →
    ∀ m : (A.piece n).val.obj X, b • m = 0)
  (hA' : ∀ (n : ℤ) (V : (Over U)ᵒᵖ) (b : (R.over U).obj.obj V),
    b ∈ RingHom.ker ((overRingHom α U).hom.app V).hom →
    ∀ m : ((A.over U).piece n).val.obj V, b • m = 0)

/-- The homomorphism from the restriction to `U` of the descent of `A` to the descent of its
restriction. -/
def descendOverHom :
    UnitalHom ((descend α A hA).over U) (descend (overRingHom α U) (A.over U) hA') :=
  descendSitePushforwardHom (F := Over.forget U) α (overRingHom α U) (𝟙 (R.over U))
    (𝟙 (R'.over U)) (by rw [Category.id_comp, Category.comp_id]) A hA hA'

/-- `descendOverHom` is an isomorphism in each degree. -/
instance isIso_descendOverHom_app (n : ℤ) : IsIso ((descendOverHom α U A hA hA').app n) :=
  isIso_descendSitePushforwardHom_app (F := Over.forget U) α (overRingHom α U) (𝟙 (R.over U))
    (𝟙 (R'.over U)) (by rw [Category.id_comp, Category.comp_id]) A hA hA' n

end SheafOfModules.GradedAlgebra
