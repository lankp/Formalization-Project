/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LowerShriekForgetLocalized.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.LowerShriekSliceEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.LowerShriekForget

/-!
# The functor `g_!` on modules and on abelian sheaves for a localization

## References

* [Stacks Project, Tag 0798](https://stacks.math.columbia.edu/tag/0798)
-/

@[expose] public noncomputable section

open CategoryTheory

universe w u r t u₁ u₂ u₃ v₁ v₂ v₃

namespace DCAG.SheafOfModules

/-- The adjoint of `α : X ⟶ G(Y)` is an isomorphism if and only if composition with `α` is
bijective. -/
theorem isIso_homEquiv_symm_iff {A : Type*} [Category A] {B : Type*} [Category B]
    {L : A ⥤ B} {G : B ⥤ A} (adj : L ⊣ G) {X : A} {Y : B} (α : X ⟶ G.obj Y) :
    IsIso ((adj.homEquiv X Y).symm α) ↔
      ∀ Z : B, Function.Bijective (fun (g : Y ⟶ Z) ↦ α ≫ G.map g) := by
  rw [isIso_iff_coyoneda_map_bijective]
  refine forall_congr' fun Z ↦ ?_
  have key : (fun (g : Y ⟶ Z) ↦ α ≫ G.map g) =
      (adj.homEquiv X Z) ∘ (fun (g : Y ⟶ Z) ↦ (adj.homEquiv X Y).symm α ≫ g) := by
    funext g
    simp only [Function.comp_apply, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply]
  rw [key, (adj.homEquiv X Z).bijective.of_comp_iff']

/-- Morphisms from a sheafification to a sheaf are those from the presheaf. -/
theorem bijective_toSheafify_comp {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J AddCommGrpCat.{w}] (P : Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (Z : Sheaf J AddCommGrpCat.{w}) :
    Function.Bijective
      (fun (h : CategoryTheory.sheafify J P ⟶ Z.obj) ↦ CategoryTheory.toSheafify J P ≫ h) := by
  constructor
  · intro h₁ h₂ h
    exact CategoryTheory.sheafify_hom_ext J h₁ h₂ Z.property h
  · intro β
    exact ⟨CategoryTheory.sheafifyLift J β Z.property, by simp⟩

section SliceEquivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (F : C ⥤ D) [F.IsContinuous J K] (R : Sheaf K RingCat.{u})
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(PresheafOfModules.pushforward.{w} (F := F) (𝟙 (F.op ⋙ R.obj))).IsRightAdjoint]
  [∀ G : Cᵒᵖ ⥤ AddCommGrpCat.{w}, F.op.HasPointwiseLeftKanExtension G]
  [∀ x : C, (Over.post (X := x) F).IsEquivalence]

open DCAG.ModuleLowerShriek

/-- Restriction of modules along `g` is a right adjoint. -/
instance isRightAdjoint_pushforward_structureMap_hom :
    (PresheafOfModules.pushforward.{w} (F := F) (structureMap J K F R).hom).IsRightAdjoint :=
  inferInstanceAs (PresheafOfModules.pushforward.{w} (F := F)
    (𝟙 (F.op ⋙ R.obj))).IsRightAdjoint

omit [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(PresheafOfModules.pushforward.{w} (F := F) (𝟙 (F.op ⋙ R.obj))).IsRightAdjoint] in
/-- The unit of `g_! ⊣ g⁻¹` for presheaves of modules is that of the left Kan extension. -/
theorem moduleLanAdjunction_unit_app (M : PresheafOfModules.{w} (F.op ⋙ R.obj)) :
    (moduleLanAdjunction F R.obj).unit.app M = moduleLanUnit F R.obj M := by
  change moduleLanUnit F R.obj M ≫ (PresheafOfModules.pushforward _).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

omit [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The abelian presheaf of `g_! M` is the left Kan extension of that of `M`. -/
theorem isLeftKanExtension_toPresheaf_pullback (M : PresheafOfModules.{w} (F.op ⋙ R.obj)) :
    ((PresheafOfModules.toPresheaf R.obj).obj
        ((PresheafOfModules.pullback.{w} (F := F) (𝟙 (F.op ⋙ R.obj))).obj M)).IsLeftKanExtension
      ((PresheafOfModules.toPresheaf (F.op ⋙ R.obj)).map
        ((PresheafOfModules.pullbackPushforwardAdjunction.{w}
          (F := F) (𝟙 (F.op ⋙ R.obj))).unit.app M)) := by
  have inst : ((PresheafOfModules.toPresheaf R.obj).obj (moduleLan F R.obj M)).IsLeftKanExtension
      ((PresheafOfModules.toPresheaf (F.op ⋙ R.obj)).map (moduleLanUnit F R.obj M)) :=
    inferInstanceAs ((F.op.leftKanExtension M.presheaf).IsLeftKanExtension
      (F.op.leftKanExtensionUnit M.presheaf))
  refine (Functor.isLeftKanExtension_iff_of_iso
    ((PresheafOfModules.toPresheaf R.obj).mapIso
      ((Adjunction.leftAdjointUniq (moduleLanAdjunction F R.obj)
        (PresheafOfModules.pullbackPushforwardAdjunction.{w}
          (F := F) (𝟙 (F.op ⋙ R.obj)))).app M))
    ((PresheafOfModules.toPresheaf (F.op ⋙ R.obj)).map (moduleLanUnit F R.obj M)) _ ?_).mp inst
  have h := Adjunction.unit_leftAdjointUniq_hom_app (moduleLanAdjunction F R.obj)
    (PresheafOfModules.pullbackPushforwardAdjunction.{w} (F := F) (𝟙 (F.op ⋙ R.obj))) M
  rw [moduleLanAdjunction_unit_app] at h
  exact congrArg (PresheafOfModules.toPresheaf (F.op ⋙ R.obj)).map h

omit [∀ G : Cᵒᵖ ⥤ AddCommGrpCat.{w}, F.op.HasPointwiseLeftKanExtension G]
  [∀ x : C, (Over.post (X := x) F).IsEquivalence] in
/-- The units of the two adjunctions of modules, on the underlying abelian sheaves. -/
private theorem toSheaf_map_unit_app_eq
    (M : SheafOfModules.{w} (inverseImageRing J K F R)) :
    (SheafOfModules.toSheaf (inverseImageRing J K F R)).map
        ((SheafOfModules.pullbackPushforwardAdjunction.{w}
          (structureMap J K F R)).unit.app M) =
      (SheafOfModules.toSheaf (inverseImageRing J K F R)).map
          ((SheafOfModules.PullbackConstruction.adjunction.{w}
            (structureMap J K F R)).unit.app M) ≫
        (F.sheafPushforwardContinuous AddCommGrpCat.{w} J K).map
          ((SheafOfModules.toSheaf R).map
            ((Adjunction.leftAdjointUniq
              (SheafOfModules.pullbackPushforwardAdjunction.{w} (structureMap J K F R))
              (SheafOfModules.PullbackConstruction.adjunction.{w}
                (structureMap J K F R))).inv.app M)) := by
  have hu := Adjunction.unit_leftAdjointUniq_hom_app
    (SheafOfModules.pullbackPushforwardAdjunction.{w} (structureMap J K F R))
    (SheafOfModules.PullbackConstruction.adjunction.{w} (structureMap J K F R)) M
  have hu' : (SheafOfModules.PullbackConstruction.adjunction.{w}
          (structureMap J K F R)).unit.app M ≫
        (SheafOfModules.pushforward.{w} (structureMap J K F R)).map
          ((Adjunction.leftAdjointUniq
            (SheafOfModules.pullbackPushforwardAdjunction.{w} (structureMap J K F R))
            (SheafOfModules.PullbackConstruction.adjunction.{w}
              (structureMap J K F R))).inv.app M) =
      (SheafOfModules.pullbackPushforwardAdjunction.{w} (structureMap J K F R)).unit.app M := by
    rw [← hu]
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  exact (congrArg _ hu').symm.trans (CategoryTheory.Functor.map_comp ..)

omit [∀ x : C, (Over.post (X := x) F).IsEquivalence] in
/-- The comparison on `M`, by the construction of the inverse image of modules. -/
private theorem lowerShriekForgetComparison_app_eq
    (M : SheafOfModules.{w} (inverseImageRing J K F R)) :
    (lowerShriekForgetComparison.{u, w} F (structureMap J K F R)).app M =
      (((F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).homEquiv
          ((SheafOfModules.toSheaf (inverseImageRing J K F R)).obj M)
          ((SheafOfModules.toSheaf R).obj
            ((SheafOfModules.forget (inverseImageRing J K F R) ⋙
              PresheafOfModules.pullback.{w} (structureMap J K F R).hom ⋙
              PresheafOfModules.sheafification (R₀ := R.obj) (𝟙 R.obj)).obj M))).symm
        ((SheafOfModules.toSheaf (inverseImageRing J K F R)).map
          ((SheafOfModules.PullbackConstruction.adjunction.{w}
            (structureMap J K F R)).unit.app M))) ≫
      (SheafOfModules.toSheaf R).map
        ((Adjunction.leftAdjointUniq
          (SheafOfModules.pullbackPushforwardAdjunction.{w} (structureMap J K F R))
          (SheafOfModules.PullbackConstruction.adjunction.{w}
            (structureMap J K F R))).inv.app M) := by
  have hc := Adjunction.homEquiv_naturality_right_symm
    (F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K)
    ((SheafOfModules.toSheaf (inverseImageRing J K F R)).map
      ((SheafOfModules.PullbackConstruction.adjunction.{w} (structureMap J K F R)).unit.app M))
    ((SheafOfModules.toSheaf R).map
      ((Adjunction.leftAdjointUniq
        (SheafOfModules.pullbackPushforwardAdjunction.{w} (structureMap J K F R))
        (SheafOfModules.PullbackConstruction.adjunction.{w}
          (structureMap J K F R))).inv.app M))
  simp only [CategoryTheory.Functor.id_obj] at hc
  exact (((Equiv.eq_symm_apply _).mpr
    (lowerShriekForgetComparison_homEquiv F (structureMap J K F R) M)).trans
      (congrArg (fun x ↦ ((F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).homEquiv
        ((SheafOfModules.toSheaf (inverseImageRing J K F R)).obj M)
        ((SheafOfModules.toSheaf R).obj
          ((SheafOfModules.pullback.{w} (structureMap J K F R)).obj M))).symm x)
        (toSheaf_map_unit_app_eq J K F R M))).trans hc

/-- The bijection between morphisms to `Z` from the sheaf associated with the inverse image of `M`
and from `M`. -/
private theorem bijective_toPresheaf_map_unit_app_comp
    (M : SheafOfModules.{w} (inverseImageRing J K F R))
    (Z : Sheaf K AddCommGrpCat.{w}) :
    Function.Bijective
    (fun (h : CategoryTheory.sheafify K
        ((PresheafOfModules.pullback.{w} (F := F) (𝟙 (F.op ⋙ R.obj))).obj M.val).presheaf ⟶
          Z.obj) ↦
      (PresheafOfModules.toPresheaf (F.op ⋙ R.obj)).map
        (((SheafOfModules.PullbackConstruction.adjunction.{w}
          (structureMap J K F R)).unit.app M).val) ≫ Functor.whiskerLeft F.op h) := by
  have inst := isLeftKanExtension_toPresheaf_pullback K F R M.val
  have hlan := (Functor.homEquivOfIsLeftKanExtension
    ((PresheafOfModules.toPresheaf R.obj).obj
      ((PresheafOfModules.pullback.{w} (F := F) (𝟙 (F.op ⋙ R.obj))).obj M.val))
    ((PresheafOfModules.toPresheaf (F.op ⋙ R.obj)).map
      ((PresheafOfModules.pullbackPushforwardAdjunction.{w}
        (F := F) (𝟙 (F.op ⋙ R.obj))).unit.app M.val)) Z.obj).bijective
  have hsh := bijective_toSheafify_comp K
    ((PresheafOfModules.pullback.{w} (F := F) (𝟙 (F.op ⋙ R.obj))).obj M.val).presheaf Z
  exact hlan.comp hsh

/-- If `g` is an equivalence on all slices, then `g_!` of modules and of abelian sheaves agree at
`M`. -/
theorem isIso_lowerShriekForgetComparison_app_of_sliceEquivalence
    (M : SheafOfModules.{w} (inverseImageRing J K F R)) :
    IsIso ((lowerShriekForgetComparison.{u, w} F (structureMap J K F R)).app M) := by
  rw [lowerShriekForgetComparison_app_eq J K F R M]
  have main : IsIso (((F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).homEquiv
      ((SheafOfModules.toSheaf (inverseImageRing J K F R)).obj M)
      ((SheafOfModules.toSheaf R).obj
        ((SheafOfModules.forget (inverseImageRing J K F R) ⋙
          PresheafOfModules.pullback.{w} (structureMap J K F R).hom ⋙
          PresheafOfModules.sheafification (R₀ := R.obj) (𝟙 R.obj)).obj M))).symm
      ((SheafOfModules.toSheaf (inverseImageRing J K F R)).map
        ((SheafOfModules.PullbackConstruction.adjunction.{w}
          (structureMap J K F R)).unit.app M))) := by
    refine (isIso_homEquiv_symm_iff (F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K) _).mpr ?_
    intro Z
    have hbij := bijective_toPresheaf_map_unit_app_comp J K F R M Z
    rw [← (((fullyFaithfulSheafToPresheaf J AddCommGrpCat.{w}).homEquiv
      (X := (SheafOfModules.toSheaf (inverseImageRing J K F R)).obj M)
      (Y := (F.sheafPushforwardContinuous AddCommGrpCat.{w} J K).obj Z)).bijective.of_comp_iff' _)]
    exact hbij.comp ((fullyFaithfulSheafToPresheaf K AddCommGrpCat.{w}).homEquiv
      (X := (SheafOfModules.toSheaf R).obj
        ((SheafOfModules.forget (inverseImageRing J K F R) ⋙
          PresheafOfModules.pullback.{w} (structureMap J K F R).hom ⋙
          PresheafOfModules.sheafification (R₀ := R.obj) (𝟙 R.obj)).obj M))
      (Y := Z)).bijective
  have := main
  infer_instance

/-- If `g` is an equivalence on all slices, then `g_!` of modules and of abelian sheaves agree. -/
theorem isIso_lowerShriekForgetComparison_of_sliceEquivalence :
    IsIso (lowerShriekForgetComparison.{u, w} F (structureMap J K F R)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun M ↦ isIso_lowerShriekForgetComparison_app_of_sliceEquivalence J K F R M

end SliceEquivalence

section Localization

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u})
  (U : C)
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(PresheafOfModules.pushforward.{w} (F := Over.forget U)
    (𝟙 ((Over.forget U).op ⋙ R.obj))).IsRightAdjoint]
  [∀ G : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{w}, (Over.forget U).op.HasPointwiseLeftKanExtension G]

omit [∀ G : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{w}, (Over.forget U).op.HasPointwiseLeftKanExtension G] in
/-- The functor `C/U ⥤ C` is an equivalence on all slices. -/
theorem isEquivalence_overPost_overForget (x : Over U) :
    (Over.post (X := x) (Over.forget U)).IsEquivalence := by
  have h : Over.post (X := x) (Over.forget U) = Over.iteratedSliceForward x := rfl
  rw [h]
  exact (Over.iteratedSliceEquiv x).isEquivalence_functor

end Localization

/-- A functor that takes a terminal object to a terminal object is final. -/
theorem final_of_isTerminal {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (F : A ⥤ B) {t : A} (ht : Limits.IsTerminal t) (ht' : Limits.IsTerminal (F.obj t)) :
    F.Final := by
  refine ⟨fun d ↦ isConnected_of_isTerminal _
    (Limits.IsTerminal.ofUniqueHom (X := StructuredArrow.mk (S := d) (ht'.from d))
      (fun X ↦ StructuredArrow.homMk (ht.from X.right) (ht'.hom_ext _ _)) ?_)⟩
  intro X f
  exact StructuredArrow.hom_ext _ _ (ht.hom_ext _ _)

/-- The functor `C/X ⥤ D/F(X)` is final. -/
instance final_overPost {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (F : A ⥤ B) (X : A) : (Over.post (X := X) F).Final :=
  final_of_isTerminal _ Over.mkIdTerminal
    (Limits.IsTerminal.ofIso Over.mkIdTerminal
      (Over.isoMk (Iso.refl _) (by simp [Over.post])))

end DCAG.SheafOfModules
