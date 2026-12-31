/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DirectImageFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.DirectImage
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Triple

/-!
# Direct images along a fully faithful functor of sites

## References

* [Stacks Project, Tag 00XT](https://stacks.math.columbia.edu/tag/00XT)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe m r w vC vD uC uD v u

namespace DCAG.SheafOfModules.RestrictScalars

/-- Restriction of scalars along `α` and then along a section of `α` is the identity on presheaves.
-/
def presheafCompIso {C : Type u} [Category.{v} C] {S T : Cᵒᵖ ⥤ RingCat.{r}} (α : S ⟶ T)
    (β : T ⟶ S) (h : β ≫ α = 𝟙 T) :
    PresheafOfModules.restrictScalars.{m} α ⋙ PresheafOfModules.restrictScalars.{m} β ≅
      𝟭 (PresheafOfModules.{m} T) := by
  let objectIso (M : PresheafOfModules.{m} T) (Z : Cᵒᵖ) :
      (((PresheafOfModules.restrictScalars.{m} α ⋙
        PresheafOfModules.restrictScalars.{m} β).obj M).obj Z) ≅ M.obj Z := by
    have hba : (α.app Z).hom.comp (β.app Z).hom = RingHom.id (T.obj Z) := by
      simpa using congrArg (fun z : T ⟶ T ↦ (z.app Z).hom) h
    exact (ModuleCat.restrictScalarsComp'App (β.app Z).hom (α.app Z).hom
        ((α.app Z).hom.comp (β.app Z).hom) rfl (M.obj Z)).symm ≪≫
      ModuleCat.restrictScalarsId'App ((α.app Z).hom.comp (β.app Z).hom) hba (M.obj Z)
  refine NatIso.ofComponents (fun M ↦ ?_) ?_
  · exact ⟨PresheafOfModules.Hom.mk (fun Z ↦ (objectIso M Z).hom) (by intro Z Z' g; ext x; rfl),
      PresheafOfModules.Hom.mk (fun Z ↦ (objectIso M Z).inv) (by intro Z Z' g; ext x; rfl),
      by ext; rfl, by ext; rfl⟩
  · intro M N φ
    ext
    rfl

/-- Restriction of scalars along `α` and then along a section of `α` is the identity on sheaves. -/
def compIso {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {S T : Sheaf J RingCat.{r}} (α : S ⟶ T) (β : T ⟶ S) (h : β ≫ α = 𝟙 T) :
    _root_.SheafOfModules.restrictScalars.{m} α ⋙ _root_.SheafOfModules.restrictScalars.{m} β ≅
      𝟭 (_root_.SheafOfModules.{m} T) := by
  let e := presheafCompIso.{m} α.hom β.hom (congrArg (fun q : T ⟶ T ↦ q.hom) h)
  refine NatIso.ofComponents (fun M ↦ ?_) ?_
  · exact ⟨⟨(e.app M.val).hom⟩, ⟨(e.app M.val).inv⟩,
      _root_.SheafOfModules.hom_ext (e.app M.val).hom_inv_id,
      _root_.SheafOfModules.hom_ext (e.app M.val).inv_hom_id⟩
  · intro M N φ
    exact _root_.SheafOfModules.hom_ext (e.hom.naturality φ.val)

/-- Restriction of scalars along an isomorphism is an equivalence. -/
def equivalence {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {S T : Sheaf J RingCat.{r}} (α : S ⟶ T) [IsIso α] :
    _root_.SheafOfModules.{m} T ≌ _root_.SheafOfModules.{m} S :=
  CategoryTheory.Equivalence.mk (_root_.SheafOfModules.restrictScalars.{m} α)
    (_root_.SheafOfModules.restrictScalars.{m} (inv α))
    (compIso.{m} α (inv α) (by simp)).symm (compIso.{m} (inv α) α (by simp))

/-- Restriction of scalars along an isomorphism is an equivalence. -/
instance isEquivalence {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {S T : Sheaf J RingCat.{r}} (α : S ⟶ T) [IsIso α] :
    (_root_.SheafOfModules.restrictScalars.{m} α).IsEquivalence :=
  (equivalence.{m} α).isEquivalence_functor

end DCAG.SheafOfModules.RestrictScalars

namespace PresheafOfModules

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (f : C ⥤ D) [f.Full] [f.Faithful] (R : Dᵒᵖ ⥤ RingCat.{r})

/-- The morphism `x ⟶ y` that a fully faithful `f` takes to a given `f(x) ⟶ f(y)`. -/
def ffIndexHom {x : Cᵒᵖ} (j : StructuredArrow (f.op.obj x) f.op) : x ⟶ j.right :=
  f.op.preimage j.hom

omit [f.Faithful] in
/-- `f` takes `ffIndexHom f j` to the morphism of `j`. -/
@[simp] lemma map_ffIndexHom {x : Cᵒᵖ} (j : StructuredArrow (f.op.obj x) f.op) :
    f.op.map (ffIndexHom f j) = j.hom := f.op.map_preimage _

/-- `ffIndexHom` respects composition. -/
lemma ffIndexHom_comp {x : Cᵒᵖ} {j k : StructuredArrow (f.op.obj x) f.op} (g : j ⟶ k) :
    ffIndexHom f j ≫ g.right = ffIndexHom f k :=
  f.op.map_injective (by
    rw [f.op.map_comp, map_ffIndexHom, map_ffIndexHom, StructuredArrow.w g])

/-- `ffIndexHom` of the identity is the identity. -/
lemma ffIndexHom_self (x : Cᵒᵖ) :
    ffIndexHom f (StructuredArrow.mk (𝟙 (f.op.obj x))) = 𝟙 x :=
  f.op.map_injective (by rw [map_ffIndexHom, f.op.map_id]; rfl)

variable (N : PresheafOfModules.{max uC vD w} (f.op ⋙ R))

/-- The compatible family of the restrictions of a section over `x`. -/
def ffCounitInvSections (x : Cᵒᵖ) (t : N.obj x) :
    directImageSections.{r, w} f R N (f.op.obj x) :=
  ⟨fun j ↦ N.map (ffIndexHom f j) t, fun {j k} g ↦ by
    rw [← N.map_comp_apply, ffIndexHom_comp f g]⟩

/-- The inverse of the counit `f^* f_* N ⟶ N`. -/
def ffDirectImageCounitInv :
    N ⟶ (directImage.{r, w} f R ⋙ pushforward₀.{max uC vD w} f R).obj N where
  app x := ModuleCat.ofHom
    { toFun := ffCounitInvSections f R N x
      map_add' := fun t t' ↦ by
        apply Subtype.ext; funext j; exact map_add _ _ _
      map_smul' := fun a t ↦ by
        apply Subtype.ext; funext j
        change N.map (ffIndexHom f j) (a • t) = R.map j.hom a • N.map (ffIndexHom f j) t
        rw [N.map_smul]
        change R.map (f.op.map (ffIndexHom f j)) a • _ = _
        rw [map_ffIndexHom] }
  naturality := by
    intro x y a
    ext t
    refine Subtype.ext (funext fun j ↦ ?_)
    change N.map (ffIndexHom f j) (N.map a t) = _
    rw [← N.map_comp_apply]
    change _ = N.map (ffIndexHom f (StructuredArrow.mk (f.op.map a ≫ j.hom))) t
    have h : a ≫ ffIndexHom f j =
        ffIndexHom f (StructuredArrow.mk (f.op.map a ≫ j.hom)) :=
      f.op.map_injective (by rw [f.op.map_comp, map_ffIndexHom, map_ffIndexHom]; rfl)
    rw [h]

/-- The counit `f^* f_* N ⟶ N` is an isomorphism for a fully faithful `f`. -/
theorem isIso_directImageModuleCounit_app :
    IsIso ((directImageModuleCounit.{r, w} f R).app N) := by
  refine ⟨ffDirectImageCounitInv f R N, ?_, ?_⟩
  · ext x s
    refine Subtype.ext (funext fun j ↦ ?_)
    change N.map (ffIndexHom f j) (s.val (StructuredArrow.mk (𝟙 (f.op.obj x)))) = s.val j
    exact s.property (StructuredArrow.homMk (ffIndexHom f j)
      (by simpa using map_ffIndexHom f j) :
      (StructuredArrow.mk (𝟙 (f.op.obj x)) : StructuredArrow (f.op.obj x) f.op) ⟶ j)
  · ext x t
    change N.map (ffIndexHom f (StructuredArrow.mk (𝟙 (f.op.obj x)))) t = t
    rw [ffIndexHom_self]
    exact ConcreteCategory.congr_hom (N.map_id ..) _

/-- The counit `f^* f_* ⟶ id` is an isomorphism for a fully faithful `f`. -/
theorem isIso_directImageModuleCounit :
    IsIso (directImageModuleCounit.{r, w} f R) := by
  have : ∀ N, IsIso ((directImageModuleCounit.{r, w} f R).app N) :=
    isIso_directImageModuleCounit_app f R
  exact NatIso.isIso_of_isIso_app _

/-- The direct image of presheaves of modules along a fully faithful functor is fully faithful. -/
def fullyFaithfulDirectImage : (directImage.{r, w} f R).FullyFaithful :=
  haveI : IsIso (pushforward₀DirectImageAdjunction.{r, w} f R).counit :=
    isIso_directImageModuleCounit f R
  (pushforward₀DirectImageAdjunction.{r, w} f R).fullyFaithfulROfIsIsoCounit

end PresheafOfModules

namespace SheafOfModules

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (f : C ⥤ D) [f.Full] [f.Faithful] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [f.IsContinuous J K] [f.IsCocontinuous J K] (O : Sheaf K RingCat.{r})

omit [f.Full] [f.Faithful] in
/-- The presheaf of the direct image of a sheaf of modules is the direct image of the presheaf. -/
theorem directImage_comp_forget :
    directImage.{r, w} f J K O ⋙ forget O =
      forget ((f.sheafPushforwardContinuous RingCat.{r} J K).obj O) ⋙
        PresheafOfModules.directImage.{r, w} f O.obj := rfl

/-- The direct image of sheaves of modules along a fully faithful functor of sites is full. -/
instance full_directImage : (directImage.{r, w} f J K O).Full :=
  haveI : (forget ((f.sheafPushforwardContinuous RingCat.{r} J K).obj O) ⋙
      PresheafOfModules.directImage.{r, w} f O.obj).Full :=
    ((fullyFaithfulForget _).comp
      (PresheafOfModules.fullyFaithfulDirectImage.{r, w} f O.obj)).full
  Functor.Full.of_comp_faithful_iso (eqToIso (directImage_comp_forget.{r, w} f J K O))

/-- The direct image of sheaves of modules along a fully faithful functor of sites is faithful. -/
instance faithful_directImage : (directImage.{r, w} f J K O).Faithful :=
  haveI : (forget ((f.sheafPushforwardContinuous RingCat.{r} J K).obj O) ⋙
      PresheafOfModules.directImage.{r, w} f O.obj).Faithful :=
    ((fullyFaithfulForget _).comp
      (PresheafOfModules.fullyFaithfulDirectImage.{r, w} f O.obj)).faithful
  Functor.Faithful.of_comp_eq (directImage_comp_forget.{r, w} f J K O)

end SheafOfModules
