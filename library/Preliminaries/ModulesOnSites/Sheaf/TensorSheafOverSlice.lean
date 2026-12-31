/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorSheafOverSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LocallyBijectiveUniqueness
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestriction

/-!
# Restriction along a functor of sites commutes with tensor products

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG (ringPresheaf)
open DCAG.SheafOfModules.TensorLocalProperties

universe v u v' u' w

attribute [local implicit_reducible]
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
  DCAG.SheafOfModules.Tensor.sheafTensor PresheafOfModules.tensorBifunctor

section SealedUnit

open DCAG.SheafOfModules.Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{w})
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The unit of sheafification is locally injective. -/
private theorem isLocallyInjective_sheafificationForgetAdjunction_unit_app
    (P : PresheafOfModules.{w} (ringSheaf R).obj) :
    PresheafOfModules.IsLocallyInjective J ((sheafificationForgetAdjunction R).unit.app P) := by
  rw [sheafificationForgetAdjunction_unit_app, PresheafOfModules.IsLocallyInjective,
    Functor.map_comp]
  infer_instance

/-- The unit of sheafification is locally surjective. -/
private theorem isLocallySurjective_sheafificationForgetAdjunction_unit_app
    (P : PresheafOfModules.{w} (ringSheaf R).obj) :
    PresheafOfModules.IsLocallySurjective J ((sheafificationForgetAdjunction R).unit.app P) := by
  rw [sheafificationForgetAdjunction_unit_app, PresheafOfModules.IsLocallySurjective,
    Functor.map_comp]
  infer_instance

end SealedUnit

namespace DCAG.SheafOfModules.TensorPower

section Whisker

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {C' : Type u'} [Category.{v'} C'] {J' : GrothendieckTopology C'}

/-- The restriction of `O` along a continuous functor is a sheaf. -/
theorem whiskerStructureIsSheaf (O : Cᵒᵖ ⥤ CommRingCat.{w})
    (hO : Presheaf.IsSheaf J (ringPresheaf O))
    (H : C' ⥤ C) [H.IsContinuous J' J] :
    Presheaf.IsSheaf J' (ringPresheaf (H.op ⋙
      O)) :=
  ((H.sheafPushforwardContinuous RingCat.{w} J' J).obj
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)).property

variable (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  (H : C' ⥤ C) [H.IsContinuous J' J] [H.IsCocontinuous J' J]
  [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}]

/-- The restriction of sheaves of modules along `H`. -/
noncomputable abbrev whiskerRestriction :
    _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⥤
      _root_.SheafOfModules.{w}
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf (H.op ⋙ O)
          (whiskerStructureIsSheaf (J' := J') O hO H)) :=
  _root_.SheafOfModules.pushforward (F := H)
    (show DCAG.SheafOfModules.TensorSheafification.structureSheaf (H.op ⋙ O)
      (whiskerStructureIsSheaf (J' := J') O hO H) ⟶
        (H.sheafPushforwardContinuous RingCat.{w} J' J).obj
          (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)
      from 𝟙 _)

/-- The restriction of presheaves of modules along `H`. -/
noncomputable abbrev whiskerPresheafRestriction :=
  PresheafOfModules.pushforward₀OfCommRingCat.{w} H O

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  [H.IsCocontinuous J' J] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] in
/-- The restriction of a morphism of sheaves of modules is that of presheaves. -/
theorem whiskerRestriction_map_val
    {M N : _root_.SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)} (ψ : M ⟶ N) :
    ((whiskerRestriction (J' := J') O hO H).map ψ).val =
      (whiskerPresheafRestriction O H).map ψ.val :=
  rfl

/-- The tensor product of presheaves commutes with restriction. -/
noncomputable abbrev whiskerPresheafTensorIso
    (F G : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)) :=
  (Functor.Monoidal.μIso (whiskerPresheafRestriction O H) F.val G.val).symm

/-- The restriction of the morphism from the presheaf `F ⊗ G` to the sheaf. -/
noncomputable abbrev whiskerTensorUnit
    (F G : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)) :
    ((whiskerPresheafRestriction O H).obj
        (PresheafOfModules.tensorObj (O := O) F.val G.val) :
      PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf (H.op ⋙ O)
        (whiskerStructureIsSheaf (J' := J') O hO H)).obj) ⟶
      ((whiskerRestriction (J' := J') O hO H).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (J := J)
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O
            (forget₂ CommRingCat RingCat) hO⟩).obj F).obj G)).val :=
  (whiskerPresheafRestriction O H).map
    ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).unit.app
      (PresheafOfModules.tensorObj (O := O) F.val G.val))

/-- The morphism from the presheaf tensor product of the restrictions to the sheaf. -/
noncomputable abbrev whiskerTensorUnit'
    (F G : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)) :
    PresheafOfModules.tensorObj (O := H.op ⋙ O)
        ((whiskerRestriction (J' := J') O hO H).obj F).val
        ((whiskerRestriction (J' := J') O hO H).obj G).val ⟶
      _root_.SheafOfModules.val
        (R := DCAG.SheafOfModules.TensorSheafification.structureSheaf (H.op ⋙ O)
          (whiskerStructureIsSheaf (J' := J') O hO H))
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w} (J := J')
          ⟨H.op ⋙ O, Presheaf.isSheaf_of_isSheaf_comp J' (H.op ⋙ O)
            (forget₂ CommRingCat RingCat) (whiskerStructureIsSheaf (J' := J') O hO H)⟩).obj
          ((whiskerRestriction (J' := J') O hO H).obj F)).obj
          ((whiskerRestriction (J' := J') O hO H).obj G)) :=
  (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
    ⟨H.op ⋙ O, Presheaf.isSheaf_of_isSheaf_comp J' (H.op ⋙ O)
      (forget₂ CommRingCat RingCat) (whiskerStructureIsSheaf (J' := J') O hO H)⟩).unit.app
    (PresheafOfModules.tensorObj (O := H.op ⋙ O)
      ((whiskerRestriction (J' := J') O hO H).obj F).val
      ((whiskerRestriction (J' := J') O hO H).obj G).val)

/-- `whiskerTensorUnit` is locally injective. -/
instance isLocallyInjective_whiskerTensorUnit
    (F G : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)) :
    PresheafOfModules.IsLocallyInjective J' (whiskerTensorUnit (J' := J') O hO H F G) := by
  let P : PresheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj :=
    PresheafOfModules.tensorObj (O := O) F.val G.val
  let R : Sheaf J CommRingCat.{w} :=
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩
  let η := (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction R).unit.app P
  have hPi : PresheafOfModules.IsLocallyInjective J η :=
    isLocallyInjective_sheafificationForgetAdjunction_unit_app R P
  exact Presheaf.isLocallyInjective_whisker J' J H
    ((PresheafOfModules.toPresheaf _).map η)

/-- `whiskerTensorUnit` is locally surjective. -/
instance isLocallySurjective_whiskerTensorUnit
    (F G : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)) :
    PresheafOfModules.IsLocallySurjective J' (whiskerTensorUnit (J' := J') O hO H F G) := by
  let P : PresheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj :=
    PresheafOfModules.tensorObj (O := O) F.val G.val
  let R : Sheaf J CommRingCat.{w} :=
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩
  let η := (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction R).unit.app P
  have hPs : PresheafOfModules.IsLocallySurjective J η :=
    isLocallySurjective_sheafificationForgetAdjunction_unit_app R P
  exact Presheaf.isLocallySurjective_whisker J' J H
    ((PresheafOfModules.toPresheaf _).map η)

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  [H.IsCocontinuous J' J] in
/-- `whiskerTensorUnit'` is locally injective. -/
instance isLocallyInjective_whiskerTensorUnit'
    (F G : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)) :
    PresheafOfModules.IsLocallyInjective J' (whiskerTensorUnit' (J' := J') O hO H F G) := by
  let Q : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
      (H.op ⋙ O) (whiskerStructureIsSheaf (J' := J') O hO H)).obj :=
    PresheafOfModules.tensorObj (O := H.op ⋙ O)
      ((whiskerRestriction (J' := J') O hO H).obj F).val
      ((whiskerRestriction (J' := J') O hO H).obj G).val
  exact isLocallyInjective_sheafificationForgetAdjunction_unit_app
    ⟨H.op ⋙ O, Presheaf.isSheaf_of_isSheaf_comp J' (H.op ⋙ O)
      (forget₂ CommRingCat RingCat) (whiskerStructureIsSheaf (J' := J') O hO H)⟩ Q

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  [H.IsCocontinuous J' J] in
/-- `whiskerTensorUnit'` is locally surjective. -/
instance isLocallySurjective_whiskerTensorUnit'
    (F G : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)) :
    PresheafOfModules.IsLocallySurjective J' (whiskerTensorUnit' (J' := J') O hO H F G) := by
  let Q : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
      (H.op ⋙ O) (whiskerStructureIsSheaf (J' := J') O hO H)).obj :=
    PresheafOfModules.tensorObj (O := H.op ⋙ O)
      ((whiskerRestriction (J' := J') O hO H).obj F).val
      ((whiskerRestriction (J' := J') O hO H).obj G).val
  exact isLocallySurjective_sheafificationForgetAdjunction_unit_app
    ⟨H.op ⋙ O, Presheaf.isSheaf_of_isSheaf_comp J' (H.op ⋙ O)
      (forget₂ CommRingCat RingCat) (whiskerStructureIsSheaf (J' := J') O hO H)⟩ Q

/-- The restriction of `F ⊗ G` is the tensor product of the restrictions. -/
noncomputable def whiskerTensorSheafIso
    (F G : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)) :
    (whiskerRestriction O hO H).obj (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      (J := J) ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O
        (forget₂ CommRingCat RingCat) hO⟩).obj F).obj G) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w} (J := J')
        ⟨(H.op ⋙ O), Presheaf.isSheaf_of_isSheaf_comp J' (H.op ⋙ O)
          (forget₂ CommRingCat RingCat) (whiskerStructureIsSheaf (J' := J') O hO H)⟩).obj
        ((whiskerRestriction O hO H).obj F)).obj ((whiskerRestriction O hO H).obj G) :=
  isoOfLocallyBijective (whiskerTensorUnit (J' := J') O hO H F G)
    (whiskerTensorUnit' (J' := J') O hO H F G)
    (isLocallyInjective_whiskerTensorUnit (J' := J') O hO H F G)
    (isLocallySurjective_whiskerTensorUnit (J' := J') O hO H F G)
    (isLocallyInjective_whiskerTensorUnit' (J' := J') O hO H F G)
    (isLocallySurjective_whiskerTensorUnit' (J' := J') O hO H F G)
    (whiskerPresheafTensorIso O hO H F G)

/-- `whiskerTensorSheafIso` in terms of `isoOfLocallyBijective`. -/
theorem whiskerTensorSheafIso_eq
    (F G : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)) :
    whiskerTensorSheafIso (J' := J') O hO H F G =
      isoOfLocallyBijective (R := DCAG.SheafOfModules.TensorSheafification.structureSheaf
          (H.op ⋙ O) (whiskerStructureIsSheaf (J' := J') O hO H))
        (whiskerTensorUnit (J' := J') O hO H F G)
        (whiskerTensorUnit' (J' := J') O hO H F G)
        (isLocallyInjective_whiskerTensorUnit (J' := J') O hO H F G)
        (isLocallySurjective_whiskerTensorUnit (J' := J') O hO H F G)
        (isLocallyInjective_whiskerTensorUnit' (J' := J') O hO H F G)
        (isLocallySurjective_whiskerTensorUnit' (J' := J') O hO H F G)
        (whiskerPresheafTensorIso O hO H F G) :=
  rfl

section Naturality

variable {F F' G G' : _root_.SheafOfModules.{w}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)}

omit [H.IsCocontinuous J' J] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] in
/-- `whiskerTensorUnit` is natural. -/
theorem whiskerTensorUnit_naturality (f : F ⟶ F') (g : G ⟶ G') :
    whiskerTensorUnit (J' := J') O hO H F G ≫
        ((whiskerRestriction (J' := J') O hO H).map
          ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (J := J)
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O
              (forget₂ CommRingCat RingCat) hO⟩).map
            (X := F)
            (Y := F') f).app G ≫
            ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (J := J)
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O
              (forget₂ CommRingCat RingCat) hO⟩).obj F').map
            (X := G)
            (Y := G') g))).val =
      (whiskerPresheafRestriction O H).map
          (PresheafOfModules.tensorHom (O := O) f.val g.val) ≫
        whiskerTensorUnit (J' := J') O hO H F' G' := by
  have pairedMap := DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map
    (R := ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩) f g
  have restriction := whiskerRestriction_map_val (J' := J') O hO H
    ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (J := J)
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).map
      (X := F)
      (Y := F') f).app G ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (J := J)
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj F').map
      (X := G)
      (Y := G') g))
  have naturality := ((whiskerPresheafRestriction O H).map_comp _ _).symm.trans
    ((congrArg (fun morphism ↦ (whiskerPresheafRestriction O H).map morphism)
        ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O
            (forget₂ CommRingCat RingCat) hO⟩).unit.naturality
          (PresheafOfModules.tensorHom (O := O) f.val g.val)).symm).trans
      ((whiskerPresheafRestriction O H).map_comp _ _))
  exact (congrArg (fun morphism ↦ whiskerTensorUnit (J' := J') O hO H F G ≫ morphism)
    restriction).trans
      ((congrArg (fun morphism ↦ whiskerTensorUnit (J' := J') O hO H F G ≫
          (whiskerPresheafRestriction O H).map morphism)
        (congrArg _root_.SheafOfModules.Hom.val pairedMap)).trans naturality)

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  [H.IsCocontinuous J' J] in
/-- `whiskerTensorUnit'` is natural. -/
theorem whiskerTensorUnit'_naturality (f : F ⟶ F') (g : G ⟶ G') :
    whiskerTensorUnit' (J' := J') O hO H F G ≫
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w} (J := J')
          ⟨(H.op ⋙ O), Presheaf.isSheaf_of_isSheaf_comp J' (H.op ⋙ O)
            (forget₂ CommRingCat RingCat) (whiskerStructureIsSheaf (J' := J') O hO H)⟩).map
          (X := ((whiskerRestriction (J' := J') O hO H).obj F))
          (Y := ((whiskerRestriction (J' := J') O hO H).obj F'))
          ((whiskerRestriction (J' := J') O hO H).map
            f)).app ((whiskerRestriction (J' := J') O hO H).obj G) ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w} (J := J')
          ⟨(H.op ⋙ O), Presheaf.isSheaf_of_isSheaf_comp J' (H.op ⋙ O)
            (forget₂ CommRingCat RingCat) (whiskerStructureIsSheaf (J' := J') O hO
              H)⟩).obj ((whiskerRestriction (J' := J') O hO H).obj F')).map
          (X := ((whiskerRestriction (J' := J') O hO H).obj G))
          (Y := ((whiskerRestriction (J' := J') O hO H).obj G'))
          ((whiskerRestriction (J' := J') O hO H).map
            g))).val =
      PresheafOfModules.tensorHom (O := (H.op ⋙ O)) ((whiskerPresheafRestriction O H).map
        f.val) ((whiskerPresheafRestriction O H).map g.val) ≫
        whiskerTensorUnit' (J' := J') O hO H F' G' := by
  have pairedMap := DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map
    (R := ⟨H.op ⋙ O, Presheaf.isSheaf_of_isSheaf_comp J' (H.op ⋙ O)
      (forget₂ CommRingCat RingCat) (whiskerStructureIsSheaf (J' := J') O hO H)⟩)
    ((whiskerRestriction (J' := J') O hO H).map f)
    ((whiskerRestriction (J' := J') O hO H).map g)
  have naturality :=
    ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
      ⟨H.op ⋙ O, Presheaf.isSheaf_of_isSheaf_comp J' (H.op ⋙ O)
        (forget₂ CommRingCat RingCat) (whiskerStructureIsSheaf (J' := J') O hO H)⟩).unit.naturality
      (PresheafOfModules.tensorHom (O := H.op ⋙ O)
        ((whiskerRestriction (J' := J') O hO H).map f).val
        ((whiskerRestriction (J' := J') O hO H).map g).val)).symm
  have tensorMapEquality := congrArg₂ (PresheafOfModules.tensorHom (O := H.op ⋙ O))
    (whiskerRestriction_map_val (J' := J') O hO H f)
    (whiskerRestriction_map_val (J' := J') O hO H g)
  exact (congrArg (fun morphism ↦ whiskerTensorUnit' (J' := J') O hO H F G ≫ morphism)
    (congrArg _root_.SheafOfModules.Hom.val pairedMap)).trans
      (naturality.trans (congrArg
        (fun morphism ↦ morphism ≫ whiskerTensorUnit' (J' := J') O hO H F' G') tensorMapEquality))

/-- `whiskerTensorSheafIso` is natural. -/
theorem whiskerTensorSheafIso_naturality (f : F ⟶ F') (g : G ⟶ G') :
    (whiskerRestriction (J' := J') O hO H).map
          ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (J := J)
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O
              (forget₂ CommRingCat RingCat) hO⟩).map
            (X := F)
            (Y := F') f).app G ≫
            ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (J := J)
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O
              (forget₂ CommRingCat RingCat) hO⟩).obj F').map
            (X := G)
            (Y := G') g)) ≫
        (whiskerTensorSheafIso (J' := J') O hO H F' G').hom =
      (whiskerTensorSheafIso (J' := J') O hO H F G).hom ≫
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w} (J := J')
          ⟨(H.op ⋙ O), Presheaf.isSheaf_of_isSheaf_comp J' (H.op ⋙ O)
            (forget₂ CommRingCat RingCat) (whiskerStructureIsSheaf (J' := J') O hO H)⟩).map
          (X := ((whiskerRestriction (J' := J') O hO H).obj F))
          (Y := ((whiskerRestriction (J' := J') O hO H).obj F'))
          ((whiskerRestriction (J' := J') O hO H).map
            f)).app ((whiskerRestriction (J' := J') O hO H).obj G) ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w} (J := J')
          ⟨(H.op ⋙ O), Presheaf.isSheaf_of_isSheaf_comp J' (H.op ⋙ O)
            (forget₂ CommRingCat RingCat) (whiskerStructureIsSheaf (J' := J') O hO
              H)⟩).obj ((whiskerRestriction (J' := J') O hO H).obj F')).map
          (X := ((whiskerRestriction (J' := J') O hO H).obj G))
          (Y := ((whiskerRestriction (J' := J') O hO H).obj G'))
          ((whiskerRestriction (J' := J') O hO H).map
            g)) := by
  rw [whiskerTensorSheafIso_eq, whiskerTensorSheafIso_eq]
  exact isoOfLocallyBijective_naturality
    (R := DCAG.SheafOfModules.TensorSheafification.structureSheaf (H.op ⋙ O)
      (whiskerStructureIsSheaf (J' := J') O hO H)) _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (whiskerTensorUnit_naturality O hO H f g) (whiskerTensorUnit'_naturality O hO H f g)
    (by
      ext : 1
      exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl))

/-- `whiskerTensorSheafIso` is natural in the second variable. -/
theorem whiskerTensorSheafIso_naturality_right
    (F : _root_.SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) (g : G ⟶ G') :
    (whiskerRestriction (J' := J') O hO H).map
          ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (J := J)
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O
              (forget₂ CommRingCat RingCat) hO⟩).map
            (X := F)
            (Y := F) (𝟙 F)).app G ≫
            ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (J := J)
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O
              (forget₂ CommRingCat RingCat) hO⟩).obj F).map
            (X := G)
            (Y := G') g)) ≫
        (whiskerTensorSheafIso (J' := J') O hO H F G').hom =
      (whiskerTensorSheafIso (J' := J') O hO H F G).hom ≫
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w} (J := J')
          ⟨(H.op ⋙ O), Presheaf.isSheaf_of_isSheaf_comp J' (H.op ⋙ O)
            (forget₂ CommRingCat RingCat) (whiskerStructureIsSheaf (J' := J') O hO H)⟩).map
          (X := ((whiskerRestriction (J' := J') O hO H).obj F))
          (Y := ((whiskerRestriction (J' := J') O hO H).obj F))
          ((whiskerRestriction (J' := J') O hO H).map
            (𝟙 F))).app ((whiskerRestriction (J' := J') O hO H).obj G) ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w} (J := J')
          ⟨(H.op ⋙ O), Presheaf.isSheaf_of_isSheaf_comp J' (H.op ⋙ O)
            (forget₂ CommRingCat RingCat) (whiskerStructureIsSheaf (J' := J') O hO
              H)⟩).obj ((whiskerRestriction (J' := J') O hO H).obj F)).map
          (X := ((whiskerRestriction (J' := J') O hO H).obj G))
          (Y := ((whiskerRestriction (J' := J') O hO H).obj G'))
          ((whiskerRestriction (J' := J') O hO H).map
            g)) :=
  whiskerTensorSheafIso_naturality O hO H (𝟙 F) g

end Naturality

/-- The isomorphisms `whiskerTensorSheafIso` for all `F`. -/
noncomputable def whiskerTensorComparison
    (L : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
      :
    TensorComparison O hO (H.op ⋙ O) (whiskerStructureIsSheaf (J' := J') O hO H)
      (whiskerRestriction O hO H) L :=
  fun M ↦ whiskerTensorSheafIso O hO H M L

/-- The restriction of `O` is the structure sheaf of the other site. -/
noncomputable def whiskerUnitIso :
    (whiskerRestriction O hO H).obj
        (_root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
          hO)) ≅
      _root_.SheafOfModules.unit
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf (H.op ⋙ O)
          (whiskerStructureIsSheaf (J' := J') O hO H)) :=
  Iso.refl _

/-- The restriction of `L^{⊗ n}` is the tensor power of the restriction. -/
noncomputable def whiskerTensorPowerIso
    (L : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (J := J)
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).IsEquivalence]
    [((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w, w, w} (J := J')
      ⟨(H.op ⋙ O), Presheaf.isSheaf_of_isSheaf_comp J' (H.op ⋙ O)
        (forget₂ CommRingCat RingCat) (whiskerStructureIsSheaf (J' := J') O hO H)⟩).flip.obj
          ((whiskerRestriction O hO H).obj L)).IsEquivalence] (n : ℤ) :
    (whiskerRestriction O hO H).obj (tensorPower O hO L n) ≅
      tensorPower (H.op ⋙ O) (whiskerStructureIsSheaf (J' := J') O hO H)
        ((whiskerRestriction O hO H).obj L) n :=
  mapTensorPowerIso O hO (H.op ⋙ O) (whiskerStructureIsSheaf (J' := J') O hO H)
    (whiskerRestriction O hO H) L (whiskerTensorComparison O hO H L) (whiskerUnitIso O hO H) n

end Whisker

/-- The restriction of `O` to `U` is a sheaf. -/
theorem sliceStructureIsSheaf {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Cᵒᵖ ⥤ CommRingCat.{w})
    (hO : Presheaf.IsSheaf J (ringPresheaf O))
      (U : C) :
    Presheaf.IsSheaf (J.over U)
      (ringPresheaf ((Over.forget U).op ⋙ O)) :=
  whiskerStructureIsSheaf O hO (Over.forget U)

section Slice

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  (U : C)
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]

/-- The isomorphism `(F ⊗ G)|_U ≅ F|_U ⊗ G|_U`. -/
noncomputable def overTensorSheafIso
    (F G : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)) :
    (whiskerRestriction O hO (Over.forget U)).obj
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (J := J)
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O
          (forget₂ CommRingCat RingCat) hO⟩).obj F).obj G) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, w, w, w}
        ⟨((Over.forget U).op ⋙ O), Presheaf.isSheaf_of_isSheaf_comp _ ((Over.forget U).op ⋙ O)
          (forget₂ CommRingCat RingCat) (sliceStructureIsSheaf O hO U)⟩).obj
        ((whiskerRestriction O hO (Over.forget U)).obj F)).obj
        ((whiskerRestriction O hO (Over.forget U)).obj G) :=
  whiskerTensorSheafIso O hO (Over.forget U) F G

/-- The isomorphism `(L^{⊗ n})|_U ≅ (L|_U)^{⊗ n}`. -/
noncomputable def overTensorPowerIso
    (L : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (J := J)
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).IsEquivalence]
    [((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, w, w, w} (J := J.over U)
      ⟨((Over.forget U).op ⋙ O), Presheaf.isSheaf_of_isSheaf_comp _ ((Over.forget U).op ⋙ O)
        (forget₂ CommRingCat RingCat) (sliceStructureIsSheaf O hO U)⟩).flip.obj
          ((whiskerRestriction O hO (Over.forget U)).obj L)).IsEquivalence] (n : ℤ) :
    (whiskerRestriction O hO (Over.forget U)).obj (tensorPower O hO L n) ≅
      tensorPower ((Over.forget U).op ⋙ O) (sliceStructureIsSheaf O hO U)
        ((whiskerRestriction O hO (Over.forget U)).obj L) n :=
  whiskerTensorPowerIso O hO (Over.forget U) L n

end Slice

end DCAG.SheafOfModules.TensorPower
