/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafFlatCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.TensorRightSplitExactness
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The tensor product of presheaves of modules preserves colimits

## Main results

* `DCAG.preservesColimitsOfSize_tensorRight`: the tensor product with a presheaf of modules
  preserves colimits.
* `DCAG.preservesColimitsOfSize_sheafTensorRight`: the same for sheaves of modules.

## References

* [Stacks Project, Tag 03EW](https://stacks.math.columbia.edu/tag/03EW)
* [Stacks Project, Tag 03EX](https://stacks.math.columbia.edu/tag/03EX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TensorProduct

universe v u w z t s s'

namespace DCAG

section General

variable {D A B : Type*} [Category D] [Category A] [Category B]

/-- The image under `G` of a leg of a colimit cocone `s`, followed by the image of the
comparison morphism `hs.desc t`, is the image of the corresponding leg of `t`. -/
lemma mapCocone_ι_app_comp_map_desc {K : D ⥤ A} {s : Cocone K} (hs : IsColimit s)
    (G : A ⥤ B) (t : Cocone K) (j : D) :
    (G.mapCocone s).ι.app j ≫ G.map (hs.desc t) = (G.mapCocone t).ι.app j := by
  simp only [Functor.mapCocone_ι_app, ← G.map_comp, hs.fac]

/-- A functor which preserves a colimit cocone turns the comparison morphism to another
colimit cocone into an isomorphism. -/
lemma isIso_map_desc {K : D ⥤ A} {s : Cocone K} (hs : IsColimit s) (G : A ⥤ B)
    [PreservesColimitsOfShape D G] {t : Cocone K} (ht : IsColimit (G.mapCocone t)) :
    IsIso (G.map (hs.desc t)) := by
  rw [(isColimitOfPreserves G hs).uniq (G.mapCocone t) _
    (mapCocone_ι_app_comp_map_desc hs G t)]
  exact ((isColimitOfPreserves G hs).nonempty_isColimit_iff_isIso_desc).1 ⟨ht⟩

/-- Conversely, a functor which preserves a colimit cocone and turns the comparison morphism
to another cocone into an isomorphism sends that cocone to a colimit cocone. -/
noncomputable def isColimitMapCocone {K : D ⥤ A} {s : Cocone K} (hs : IsColimit s)
    (G : A ⥤ B) [PreservesColimitsOfShape D G] (t : Cocone K)
    (h : IsIso (G.map (hs.desc t))) : IsColimit (G.mapCocone t) := by
  haveI : IsIso ((isColimitOfPreserves G hs).desc (G.mapCocone t)) := by
    rw [← (isColimitOfPreserves G hs).uniq (G.mapCocone t) _
      (mapCocone_ι_app_comp_map_desc hs G t)]
    exact h
  exact (isColimitOfPreserves G hs).ofPointIso

end General

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- Tensoring presheaves of modules on the right with `F` preserves colimits. -/
instance preservesColimitsOfSize_tensorRight (F : PresheafOfModules.{w} (ringPresheaf O)) :
    PreservesColimitsOfSize.{w, w}
      (presheafTensorRight F : PresheafOfModules.{w} (ringPresheaf O) ⥤ _) where
  preservesColimitsOfShape := ⟨⟨fun hc ↦ ⟨by
    refine PresheafOfModules.evaluationJointlyReflectsColimits _ _ (fun X ↦ ?_)
    haveI : PreservesColimits (MonoidalCategory.tensorRight
        (show ModuleCat.{w} ((ringPresheaf O).obj X) from F.obj X)) :=
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight _)
    exact isColimitOfPreserves (MonoidalCategory.tensorRight
      (show ModuleCat.{w} ((ringPresheaf O).obj X) from F.obj X))
      (isColimitOfPreserves (PresheafOfModules.evaluation _ X) hc)⟩⟩⟩

/-- Tensoring presheaves of modules on the right with `F` preserves finite colimits. -/
instance preservesFiniteColimits_tensorRight (F : PresheafOfModules.{w} (ringPresheaf O)) :
    PreservesFiniteColimits
      (presheafTensorRight F : PresheafOfModules.{w} (ringPresheaf O) ⥤ _) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

/-- Tensoring on the right, as a functor of the *second* variable: the natural
transformation `presheafTensorRight N ⟶ presheafTensorRight N'` induced by `α : N ⟶ N'`. -/
noncomputable def tensorRightNatTrans {N N' : PresheafOfModules.{z} (ringPresheaf O)}
    (α : N ⟶ N') :
    (presheafTensorRight N : PresheafOfModules.{z} (ringPresheaf O) ⥤ _) ⟶ presheafTensorRight N'
      where
  app M := tensorMapRight M α
  naturality _ _ _ := by
    apply PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    rfl

/-- The component of `DCAG.tensorRightNatTrans α` at `M` is `DCAG.tensorMapRight M α`. -/
@[simp]
lemma tensorRightNatTrans_app {N N' : PresheafOfModules.{z} (ringPresheaf O)} (α : N ⟶ N')
    (M : PresheafOfModules.{z} (ringPresheaf O)) :
    (tensorRightNatTrans α).app M = tensorMapRight M α := rfl

section Sheaf

variable {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max t w}]
  [HasWeakSheafify J AddCommGrpCat.{max t w}]

/-- Sheafification of presheaves of modules over the sheaf of rings underlying `O`. -/
noncomputable abbrev moduleSheafification
    (O : Sheaf J CommRingCat.{w}) :
    PresheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj ⥤
      SheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O) :=
  PresheafOfModules.sheafification (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)

variable (O : Sheaf J CommRingCat.{w})

/-- The identity of the presheaf of rings underlying `O`, viewed as the locally bijective comparison
morphism to the underlying presheaf of the associated sheaf of rings. -/
noncomputable abbrev ringSheafCompare :
    ringPresheaf O.obj ⟶ (DCAG.SheafOfModules.Tensor.ringSheaf O).obj :=
  𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj

-- Without the omission the universe `t` occurs in no conclusion and the instances are not found.
omit [J.WEqualsLocallyBijective AddCommGrpCat.{max t w}]
  [HasWeakSheafify J AddCommGrpCat.{max t w}] in
/-- The morphism `DCAG.ringSheafCompare O` is locally injective. -/
instance isLocallyInjective_ringSheafCompare :
    Presheaf.IsLocallyInjective J (ringSheafCompare O) :=
  Presheaf.isLocallyInjective_of_injective _ _ fun _ _ _ h ↦ h

omit [J.WEqualsLocallyBijective AddCommGrpCat.{max t w}]
  [HasWeakSheafify J AddCommGrpCat.{max t w}] in
/-- The morphism `DCAG.ringSheafCompare O` is locally surjective. -/
instance isLocallySurjective_ringSheafCompare :
    Presheaf.IsLocallySurjective J (ringSheafCompare O) :=
  Presheaf.isLocallySurjective_of_surjective _ _ fun _ b ↦ ⟨b, rfl⟩

/-- The functor `- ⊗ F` on presheaves of modules, for modules in one universe. -/
noncomputable abbrev tensorRightOf
    (N : PresheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    PresheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj ⥤
      PresheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj :=
  presheafTensorRight N

/-- Tensoring presheaves of modules on the right with `N` preserves colimits. -/
instance preservesColimitsOfSize_tensorRightOf
    (N : PresheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    PreservesColimitsOfSize.{max t w, max t w} (tensorRightOf O N) :=
  preservesColimitsOfSize_tensorRight_split (O := O.obj) N

/-- Tensoring presheaves of modules on the right with `N` preserves finite colimits. -/
instance preservesFiniteColimits_tensorRightOf
    (N : PresheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    PreservesFiniteColimits (tensorRightOf O N) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

/-- Sheafifying the underlying presheaf of modules of a sheaf of modules gives it back:
the counit of the sheafification adjunction is an isomorphism. -/
noncomputable def forgetCompModuleSheafificationIso :
    SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙ moduleSheafification O ≅
      𝟭 _ := by
  have e := asIso ((PresheafOfModules.sheafificationAdjunction
    (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).counit)
  exact e

/-- The tensor product of sheaves of modules is right exact in the first variable. -/
@[ega "0 4.1.5" "partial"]
noncomputable def isColimitSheafTensorRightMapCocone
    (F : SheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    {D : Type s} [Category.{s'} D]
    {K : D ⥤ SheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    [HasColimitsOfShape D
      (PresheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)]
    [PreservesColimitsOfShape D (tensorRightOf O F.val)]
    (c : Cocone K) (hc : IsColimit c) :
    IsColimit (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max t w, max t w} O).flip.obj
      F).mapCocone c) := by
  have hP : IsColimit (colimit.cocone
      (K ⋙ SheafOfModules.forget.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O))) :=
    colimit.isColimit _
  haveI : PreservesColimitsOfShape D
      (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙ moduleSheafification O) :=
    preservesColimitsOfShape_of_natIso (forgetCompModuleSheafificationIso O).symm
  haveI hu : IsIso ((moduleSheafification O).map
      (hP.desc ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O)).mapCocone c))) :=
    isIso_map_desc hP (moduleSheafification O) (isColimitOfPreserves
      (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
        moduleSheafification O) hc)
  have hW := W_toPresheaf_map_of_isIso (O := O.obj) (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
    (ringSheafCompare O) _ hu
  haveI := hW.isLocallyInjective
  haveI := hW.isLocallySurjective
  haveI : PreservesColimitsOfSize.{s', s} (DCAG.SheafOfModules.Tensor.sheafification O) :=
    (DCAG.SheafOfModules.Tensor.sheafificationAdjunction O).leftAdjoint_preservesColimits
  refine isColimitMapCocone hP
    (tensorRightOf O F.val ⋙ DCAG.SheafOfModules.Tensor.sheafification O)
    ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O)).mapCocone c) ?_
  rw [DCAG.SheafOfModules.Tensor.sheafification_def]
  exact isIso_sheafification_map_tensorRight_map (O := O.obj)
    (R := DCAG.SheafOfModules.Tensor.ringSheaf O) (N := F.val) (ringSheafCompare O)
    (hP.desc ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O)).mapCocone c))

/-- Tensoring sheaves of modules on the right with `F` preserves colimits. -/
instance preservesColimitsOfSize_sheafTensorRight
    (F : SheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    PreservesColimitsOfSize.{max t w, max t w}
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max t w, max t w} O).flip.obj F) where
  preservesColimitsOfShape :=
    ⟨⟨fun hc ↦ ⟨isColimitSheafTensorRightMapCocone O F _ hc⟩⟩⟩

/-- Tensoring sheaves of modules on the right with `F` preserves finite colimits. -/
instance preservesFiniteColimits_sheafTensorRight
    (F : SheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    PreservesFiniteColimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, max t w, max t w} O).flip.obj F) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

section FlatCover

variable [HasSheafify J AddCommGrpCat.{max t w}]
  (G : SheafOfModules.{max t w} (DCAG.SheafOfModules.Tensor.ringSheaf O))

/-- Sheafifying the underlying presheaf of modules of a sheaf of modules returns it. -/
noncomputable def sheafifyValIso : (moduleSheafification O).obj G.val ≅ G :=
  (forgetCompModuleSheafificationIso O).app G

end FlatCover

end Sheaf

/-! ### Universes with sheafification -/

end DCAG
