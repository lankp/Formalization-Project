/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LowerShriekForgetLocalized.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.ModulesOnSites.Presheaf.LowerShriekSliceEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.LowerShriekForget
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Lower shriek of abelian sheaves commutes with localization

Let `u : C ⥤ D` be a continuous functor of sites, let `g : Sh(C) ⟶ Sh(D)` be the associated
morphism of topoi and let `U` be an object of `C`, with `V = u(U)`. Stacks 03EG localizes `u` at
`U`: the functor `u' = Over.post u : C/U ⥤ D/V` sits in a commutative square

```
  C/U --j_U--> C
   | u'         | u
   v            v
  D/V --j_V--> D
```

with the two localization functors. This file proves two consequences of that square used in
Stacks 0798. The first is the identity for lower shriek of abelian sheaves

`g_!^{Ab} j_{U!} = j_{V!} (g')^{Ab}_!`.

The second is that the extension by zero of a module along `j_U` has the extension by zero of the
underlying abelian sheaf as its underlying abelian sheaf: the comparison transformation of
Stacks 0798 is an isomorphism for the localization morphism `j_U`. For a general morphism of
ringed sites it is not, by `DCAG.SheafOfModules.lowerShriekForget_not_isomorphic`.

## Main results

* `DCAG.SheafOfModules.abelianShriekOverIso`: the square of lower shriek functors on abelian
  sheaves, `j_{U!}` followed by `g_!^{Ab}` is `(g')^{Ab}_!` followed by `j_{V!}`.
* `DCAG.SheafOfModules.isIso_lowerShriekForgetComparison_of_sliceEquivalence`: the comparison
  transformation of Stacks 0798 is an isomorphism whenever every slice functor of the functor of
  sites is an equivalence and the structure morphism of rings is the identity of `g^{-1} O_D`.
* `DCAG.SheafOfModules.lowerShriekForgetOverForgetIso`: forgetting the module structure commutes
  with extension by zero along `C/U ⥤ C`.
* `DCAG.SheafOfModules.homEquiv_comp_lowerShriekForgetComparison`: the composition law for the
  comparison transformation along a composite functor of sites.
* `DCAG.SheafOfModules.lowerShriekForgetComparison_localizedSquare`: the comparison
  transformation is compatible with the localized square, read in its two ways.
* `DCAG.SheafOfModules.localizedStructureSheafComparison`: the canonical map
  `(g')_!^{Ab} O_U ⟶ O_{u(U)}`.

## References

* [Stacks Project, Tag 0798](https://stacks.math.columbia.edu/tag/0798)
* [Stacks Project, Tag 03EG](https://stacks.math.columbia.edu/tag/03EG)
* [Stacks Project, Tag 04BG](https://stacks.math.columbia.edu/tag/04BG)
* [Stacks Project, Tag 03DI](https://stacks.math.columbia.edu/tag/03DI)
-/

@[expose] public noncomputable section

open CategoryTheory

universe w u r t u₁ u₂ u₃ v₁ v₂ v₃

namespace DCAG.SheafOfModules

/-- A morphism obtained as an adjoint transpose is an isomorphism exactly when the datum it
transposes is universal: `(adj.homEquiv X Y).symm α` is invertible if and only if every morphism
`X ⟶ G Z` factors uniquely through `α`. -/
theorem isIso_homEquiv_symm_iff {A : Type*} [Category A] {B : Type*} [Category B]
    {L : A ⥤ B} {G : B ⥤ A} (adj : L ⊣ G) {X : A} {Y : B} (α : X ⟶ G.obj Y) :
    IsIso ((adj.homEquiv X Y).symm α) ↔
      ∀ Z : B, Function.Bijective (fun (g : Y ⟶ Z) => α ≫ G.map g) := by
  rw [isIso_iff_coyoneda_map_bijective]
  refine forall_congr' fun Z => ?_
  have key : (fun (g : Y ⟶ Z) => α ≫ G.map g) =
      (adj.homEquiv X Z) ∘ (fun (g : Y ⟶ Z) => (adj.homEquiv X Y).symm α ≫ g) := by
    funext g
    simp only [Function.comp_apply, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply]
  rw [key, (adj.homEquiv X Z).bijective.of_comp_iff']

/-- Precomposition with the canonical map from a presheaf to its sheafification is bijective on
morphisms to a sheaf. -/
theorem bijective_toSheafify_comp {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J AddCommGrpCat.{w}] (P : Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (Z : Sheaf J AddCommGrpCat.{w}) :
    Function.Bijective
      (fun (h : CategoryTheory.sheafify J P ⟶ Z.obj) => CategoryTheory.toSheafify J P ≫ h) := by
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

/-- The left adjoint of restriction along `g : (C, g^{-1} O_D) ⟶ (D, O_D)` exists as soon as it
does for the identity of `F.op ⋙ O_D`. -/
instance isRightAdjoint_pushforward_structureMap_hom :
    (PresheafOfModules.pushforward.{w} (F := F) (structureMap J K F R).hom).IsRightAdjoint :=
  inferInstanceAs (PresheafOfModules.pushforward.{w} (F := F)
    (𝟙 (F.op ⋙ R.obj))).IsRightAdjoint

omit [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(PresheafOfModules.pushforward.{w} (F := F) (𝟙 (F.op ⋙ R.obj))).IsRightAdjoint] in
/-- The unit of the concrete lower-shriek adjunction on presheaves of modules is the unit of the
left Kan extension of the underlying abelian presheaf. -/
theorem moduleLanAdjunction_unit_app (M : PresheafOfModules.{w} (F.op ⋙ R.obj)) :
    (moduleLanAdjunction F R.obj).unit.app M = moduleLanUnit F R.obj M := by
  change moduleLanUnit F R.obj M ≫ (PresheafOfModules.pushforward _).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

omit [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The underlying abelian presheaf of lower shriek on presheaves of modules is the left Kan
extension of the underlying abelian presheaf, with the forgotten unit as its unit. -/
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

/-- The comparison transformation of Stacks 0798 is an isomorphism at every sheaf of modules
when every slice functor of the functor of sites is an equivalence and the structure morphism of
rings is the identity of `g^{-1} O_D`. -/
theorem isIso_lowerShriekForgetComparison_app_of_sliceEquivalence
    (M : SheafOfModules.{w} (inverseImageRing J K F R)) :
    IsIso ((lowerShriekForgetComparison.{u, w} F (structureMap J K F R)).app M) := by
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
  have key : (SheafOfModules.toSheaf (inverseImageRing J K F R)).map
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
    rw [← hu', CategoryTheory.Functor.map_comp]
    rfl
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
  have hfinal : (lowerShriekForgetComparison.{u, w} F (structureMap J K F R)).app M =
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
            (structureMap J K F R))).inv.app M) :=
    (((Equiv.eq_symm_apply _).mpr
      (lowerShriekForgetComparison_homEquiv F (structureMap J K F R) M)).trans
        (congrArg (fun x => ((F.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).homEquiv
          ((SheafOfModules.toSheaf (inverseImageRing J K F R)).obj M)
          ((SheafOfModules.toSheaf R).obj
            ((SheafOfModules.pullback.{w} (structureMap J K F R)).obj M))).symm x) key)).trans hc
  rw [hfinal]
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
    have hbij : Function.Bijective
        (fun (h : CategoryTheory.sheafify K
            ((PresheafOfModules.pullback.{w} (F := F) (𝟙 (F.op ⋙ R.obj))).obj M.val).presheaf ⟶
              Z.obj) =>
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

/-- The comparison transformation of Stacks 0798 is an isomorphism of functors when every slice
functor of the functor of sites is an equivalence and the structure morphism of rings is the
identity of `g^{-1} O_D`. -/
theorem isIso_lowerShriekForgetComparison_of_sliceEquivalence :
    IsIso (lowerShriekForgetComparison.{u, w} F (structureMap J K F R)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun M => isIso_lowerShriekForgetComparison_app_of_sliceEquivalence J K F R M

end SliceEquivalence

section Localization

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u})
  (U : C)
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(PresheafOfModules.pushforward.{w} (F := Over.forget U)
    (𝟙 ((Over.forget U).op ⋙ R.obj))).IsRightAdjoint]
  [∀ G : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{w}, (Over.forget U).op.HasPointwiseLeftKanExtension G]

omit [∀ G : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{w}, (Over.forget U).op.HasPointwiseLeftKanExtension G] in
/-- Every slice functor of a localization functor `C/U ⥤ C` is an equivalence. -/
theorem isEquivalence_overPost_overForget (x : Over U) :
    (Over.post (X := x) (Over.forget U)).IsEquivalence := by
  have h : Over.post (X := x) (Over.forget U) = Over.iteratedSliceForward x := rfl
  rw [h]
  exact (Over.iteratedSliceEquiv x).isEquivalence_functor

end Localization

/-- A functor between categories with terminal objects which carries one to the other is
final. -/
theorem final_of_isTerminal {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (F : A ⥤ B) {t : A} (ht : Limits.IsTerminal t) (ht' : Limits.IsTerminal (F.obj t)) :
    F.Final := by
  refine ⟨fun d => isConnected_of_isTerminal _
    (Limits.IsTerminal.ofUniqueHom (X := StructuredArrow.mk (S := d) (ht'.from d))
      (fun X => StructuredArrow.homMk (ht.from X.right) (ht'.hom_ext _ _)) ?_)⟩
  intro X f
  exact StructuredArrow.hom_ext _ _ (ht.hom_ext _ _)

/-- Localizing a continuous functor of sites is final: `Over.post u : C/U ⥤ D/u(U)` is a final
functor. -/
instance final_overPost {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (F : A ⥤ B) (X : A) : (Over.post (X := X) F).Final :=
  final_of_isTerminal _ Over.mkIdTerminal
    (Limits.IsTerminal.ofIso Over.mkIdTerminal
      (Over.isoMk (Iso.refl _) (by simp [Over.post])))

end DCAG.SheafOfModules

end
