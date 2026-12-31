/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InverseSection/TensorPowerSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SectionPowerMorphism
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestrictOpen
public import Preliminaries.SheavesOfModules.NonvanishingTrivialize.Basic

/-!
# Multiplying an arbitrary module by a power of a nonvanishing section

## Main definitions

* `DCAG.InverseSection.tensorSectionHom`: multiplication by a global section: the morphism `ℱ ⟶ ℱ ⊗
  𝒩` attached to a morphism `σ : 𝒪 ⟶ 𝒩` out of the structure sheaf, namely the inverse of the right
  unit constraint followed by left whiskering with `σ`.

## Main results

* `DCAG.InverseSection.bijective_val_app_of_isIso`: a component of an isomorphism of sheaves of
  modules on a site is bijective on sections: evaluation at an object is a functor, and isomorphisms
  in `ModuleCat` are bijective.
* `DCAG.InverseSection.isIso_toPresheaf_app_of_bijective`: a component of a morphism of sheaves of
  modules is an isomorphism of abelian groups as soon as it is bijective on sections.
* `DCAG.InverseSection.isIso_whiskerRestriction_map_of_bijective_app`: a morphism of sheaves of
  modules bijective on the sections over every object in the image of a functor of sites restricts
  to an isomorphism along that functor.
* `DCAG.InverseSection.isIso_whiskerRestriction_map_tensorSectionHom`: multiplication by a morphism
  out of the structure sheaf that restricts to an isomorphism restricts to an isomorphism.
* `DCAG.InverseSection.isIso_whiskerRestriction_map_sectionPowerHom`: if multiplication by a global
  section `s` restricts to an isomorphism, so does the morphism representing `sⁿ`.
* `DCAG.InverseSection.isIso_whiskerRestriction_map_sectionPowerAction`: multiplication by `sⁿ`
  restricts to an isomorphism as soon as multiplication by `s` does, for an arbitrary module in the
  first factor.
* `DCAG.InverseSection.isIso_restrict_unitHomEquiv_symm`: multiplication by a global section
  restricts to an isomorphism on every open inside its nonvanishing locus, for restriction along the
  open-image functor of that open.
* `DCAG.InverseSection.bijective_sectionPowerAction_app`: for an arbitrary module `ℱ`, an arbitrary
  natural number `n` and every open `W` inside the nonvanishing locus of `s`, the map `Γ(W, ℱ) →
  Γ(W, ℱ ⊗ L ^⊗ n)`, `t ↦ t ⊗ (sⁿ)|_W`, is bijective.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public section

universe v u v' u' v₂ u₂ v₃ u₃ w

open CategoryTheory TopologicalSpace Opposite MonoidalCategory AlgebraicGeometry
open scoped DCAG.NonvanishingTrivialize
open DCAG.SheafOfModules.TensorSheafification
open DCAG.SheafOfModules.TensorPower
open DCAG.SheafOfModules (sectionPowerAction sectionPowerHom tensorLeftFunctorObjUnitIso)

namespace DCAG.InverseSection

/-! ### Isomorphy with explicit hypotheses

Mathlib's `IsIso` instances, restated over an abstract category with the `IsIso` hypotheses
explicit. See the implementation notes: in the categories of sheaves of modules occurring below
the sheaf of rings is not recoverable from a morphism's type, so instance search cannot be used.
-/

private theorem isIso_map_comp {D : Type u₂} [Category.{v₂} D] {D' : Type u₃} [Category.{v₃} D']
    (Fn : D ⥤ D') {A B E : D} {f : A ⟶ B} {g : B ⟶ E} (hf : IsIso (Fn.map f))
    (hg : IsIso (Fn.map g)) : IsIso (Fn.map (f ≫ g)) := by
  rw [Fn.map_comp]
  exact IsIso.comp_isIso' hf hg

/-- A component of an isomorphism of sheaves of modules on a site is bijective on sections:
evaluation at an object is a functor, and isomorphisms in `ModuleCat` are bijective. -/
theorem bijective_val_app_of_isIso {C : Type u} [Category.{v} C] {K : GrothendieckTopology C}
    {R : Sheaf K RingCat.{w}} {M N : SheafOfModules.{w} R} (f : M ⟶ N) (hf : IsIso f) (Y : Cᵒᵖ) :
    Function.Bijective fun m : M.val.obj Y ↦ f.val.app Y m := by
  let _ := hf
  exact (ConcreteCategory.isIso_iff_bijective ((_root_.SheafOfModules.evaluation R Y).map f)).mp
    inferInstance

section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {C' : Type u'} [Category.{v'} C'] {J' : GrothendieckTopology C'}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Multiplication by a global section: the morphism `ℱ ⟶ ℱ ⊗ 𝒩` attached to a morphism `σ : 𝒪 ⟶ 𝒩`
out of the structure sheaf, namely the inverse of the right unit constraint followed by left
whiskering with `σ`. -/
noncomputable def tensorSectionHom (F N : SheafOfModules.{w} (structureSheaf O hO))
    (σ : SheafOfModules.unit (structureSheaf O hO) ⟶ N) :
    F ⟶ ((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj F).obj N :=
  (tensorLeftFunctorObjUnitIso O hO F).inv ≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj F).map σ

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- A component of a morphism of sheaves of modules is an isomorphism of abelian groups as soon as
it is bijective on sections. -/
theorem isIso_toPresheaf_app_of_bijective
    {M N : SheafOfModules.{w} (structureSheaf O hO)} (ψ : M ⟶ N) (Y : Cᵒᵖ)
    (h : Function.Bijective fun m : M.val.obj Y ↦ ψ.val.app Y m) :
    IsIso (((PresheafOfModules.toPresheaf (structureSheaf O hO).obj).map
      ((SheafOfModules.forget (structureSheaf O hO)).map ψ)).app Y) := by
  rwa [← isIso_iff_of_reflects_iso _ (forget AddCommGrpCat.{w}), isIso_iff_bijective]

variable (H : C' ⥤ C) [H.IsContinuous J' J] [H.IsCocontinuous J' J]
  [J'.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J' AddCommGrpCat.{w}]

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  [H.IsCocontinuous J' J] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] in
/-- A morphism of sheaves of modules bijective on the sections over every object in the image of a
functor of sites restricts to an isomorphism along that functor. -/
theorem isIso_whiskerRestriction_map_of_bijective_app
    {M N : SheafOfModules.{w} (structureSheaf O hO)} (ψ : M ⟶ N)
    (h : ∀ Y : C', Function.Bijective fun m : M.val.obj (op (H.obj Y)) ↦
      ψ.val.app (op (H.obj Y)) m) :
    IsIso ((whiskerRestriction (J' := J') O hO H).map ψ) := by
  have happ : ∀ Y : C'ᵒᵖ, IsIso (((PresheafOfModules.toPresheaf
      (structureSheaf (H.op ⋙ O) (whiskerStructureIsSheaf (J' := J') O hO H)).obj).map
        ((SheafOfModules.forget
          (structureSheaf (H.op ⋙ O) (whiskerStructureIsSheaf (J' := J') O hO H))).map
            ((whiskerRestriction (J' := J') O hO H).map ψ))).app Y) := by
    intro Y
    change IsIso (((PresheafOfModules.toPresheaf (structureSheaf O hO).obj).map
      ((SheafOfModules.forget (structureSheaf O hO)).map ψ)).app (op (H.obj Y.unop)))
    exact isIso_toPresheaf_app_of_bijective O hO ψ _ (h Y.unop)
  have h2 : IsIso ((PresheafOfModules.toPresheaf
      (structureSheaf (H.op ⋙ O) (whiskerStructureIsSheaf (J' := J') O hO H)).obj).map
        ((SheafOfModules.forget
          (structureSheaf (H.op ⋙ O) (whiskerStructureIsSheaf (J' := J') O hO H))).map
            ((whiskerRestriction (J' := J') O hO H).map ψ))) := NatIso.isIso_of_isIso_app _
  have h3 : IsIso ((SheafOfModules.forget
      (structureSheaf (H.op ⋙ O) (whiskerStructureIsSheaf (J' := J') O hO H))).map
        ((whiskerRestriction (J' := J') O hO H).map ψ)) :=
    isIso_of_reflects_iso _ (PresheafOfModules.toPresheaf
      (structureSheaf (H.op ⋙ O) (whiskerStructureIsSheaf (J' := J') O hO H)).obj)
  exact isIso_of_reflects_iso _ (SheafOfModules.forget
    (structureSheaf (H.op ⋙ O) (whiskerStructureIsSheaf (J' := J') O hO H)))

/-- Tensoring with `F` a morphism `σ` out of the structure sheaf that restricts to an isomorphism
gives a morphism that restricts to an isomorphism. -/
private theorem isIso_whiskerRestriction_map_sheafTensor
    (F N : SheafOfModules.{w} (structureSheaf O hO))
    (σ : SheafOfModules.unit (structureSheaf O hO) ⟶ N)
    (hσ : IsIso ((whiskerRestriction (J' := J') O hO H).map σ)) :
    IsIso ((whiskerRestriction (J' := J') O hO H).map
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj F).map
          σ)) := by
  have hr : IsIso ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨H.op ⋙ O, Presheaf.isSheaf_of_isSheaf_comp _ (H.op ⋙ O) (forget₂ CommRingCat RingCat)
        (whiskerStructureIsSheaf (J' := J') O hO H)⟩)).map
      (((whiskerRestriction (J' := J') O hO H).map (𝟙 F),
        (whiskerRestriction (J' := J') O hO H).map σ) : (_, _) ⟶ (_, _))) :=
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w}
      ⟨H.op ⋙ O, Presheaf.isSheaf_of_isSheaf_comp _ (H.op ⋙ O)
        (forget₂ CommRingCat RingCat) (whiskerStructureIsSheaf (J' := J') O hO H)⟩)).mapIso
          (((whiskerRestriction (J' := J') O hO H).mapIso (Iso.refl F)).prod
            (@asIso _ _ _ _ ((whiskerRestriction (J' := J') O hO H).map σ) hσ))).isIso_hom
  have key := whiskerTensorSheafIso_naturality_right (J' := J') O hO H F σ
  let sourceTensor := DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w}
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩
  have sourceIdentity := congrArg
    (fun transformation ↦ transformation.app (SheafOfModules.unit (structureSheaf O hO)))
    (sourceTensor.map_id F)
  have sourceAction :=
    (congrArg (fun morphism ↦ morphism ≫ (sourceTensor.obj F).map σ) sourceIdentity).trans
      (Category.id_comp ((sourceTensor.obj F).map σ))
  have normalizedKey := key.symm.trans (congrArg (fun morphism ↦
    (whiskerRestriction (J' := J') O hO H).map morphism ≫
      (whiskerTensorSheafIso (J' := J') O hO H F N).hom) sourceAction)
  have hcomp := normalizedKey ▸
    IsIso.comp_isIso' (whiskerTensorSheafIso (J' := J') O hO H F
      (SheafOfModules.unit (structureSheaf O hO))).isIso_hom hr
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _
    (whiskerTensorSheafIso (J' := J') O hO H F N).isIso_hom hcomp

/-- Multiplication by a morphism out of the structure sheaf that restricts to an isomorphism
restricts to an isomorphism. -/
theorem isIso_whiskerRestriction_map_tensorSectionHom
    (F N : SheafOfModules.{w} (structureSheaf O hO))
    (σ : SheafOfModules.unit (structureSheaf O hO) ⟶ N)
    (hσ : IsIso ((whiskerRestriction (J' := J') O hO H).map σ)) :
    IsIso ((whiskerRestriction (J' := J') O hO H).map (tensorSectionHom O hO F N σ)) :=
  isIso_map_comp (whiskerRestriction (J' := J') O hO H)
    ((whiskerRestriction (J' := J') O hO H).mapIso (tensorLeftFunctorObjUnitIso O hO F)).isIso_inv
    (isIso_whiskerRestriction_map_sheafTensor O hO H F N σ hσ)

variable (L : SheafOfModules.{w} (structureSheaf O hO))
  [((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w}
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
      L).IsEquivalence]

/-- If multiplication by a global section `s` restricts to an isomorphism, so does the morphism
representing `sⁿ`. -/
theorem isIso_whiskerRestriction_map_sectionPowerHom (s : L.sections)
    (hs : IsIso ((whiskerRestriction (J' := J') O hO H).map (L.unitHomEquiv.symm s))) (n : ℕ) :
    IsIso ((whiskerRestriction (J' := J') O hO H).map (sectionPowerHom O hO L s n)) := by
  induction n with
  | zero =>
      change IsIso ((whiskerRestriction (J' := J') O hO H).map (𝟙 _))
      infer_instance
  | succ n ih =>
      have hmid : IsIso ((whiskerRestriction (J' := J') O hO H).map
          (tensorSectionHom O hO (tensorPower O hO L n) L (L.unitHomEquiv.symm s))) :=
        isIso_whiskerRestriction_map_tensorSectionHom O hO H _ L _ hs
      have hstep : IsIso ((whiskerRestriction (J' := J') O hO H).map
          (tensorPowerSuccIso O hO L n).hom) :=
        ((whiskerRestriction (J' := J') O hO H).mapIso (tensorPowerSuccIso O hO L n)).isIso_hom
      exact isIso_map_comp (whiskerRestriction (J' := J') O hO H) ih
        (isIso_map_comp (whiskerRestriction (J' := J') O hO H) hmid hstep)

/-- Multiplication by `sⁿ` restricts to an isomorphism as soon as multiplication by `s` does, for an
arbitrary module in the first factor. -/
theorem isIso_whiskerRestriction_map_sectionPowerAction (s : L.sections)
    (hs : IsIso ((whiskerRestriction (J' := J') O hO H).map (L.unitHomEquiv.symm s)))
    (F : SheafOfModules.{w} (structureSheaf O hO)) (n : ℕ) :
    IsIso ((whiskerRestriction (J' := J') O hO H).map
      (sectionPowerAction O hO L F n (sectionPowerHom O hO L s n))) :=
  isIso_whiskerRestriction_map_tensorSectionHom O hO H F _ _
    (isIso_whiskerRestriction_map_sectionPowerHom O hO H L s hs n)

end Site

section RingedSpace

variable (X : RingedSpace.{u, u})

variable (L : SheafOfModules.{u} (_root_.structureSheaf X.sheaf))
  [DCAG.SheafOfModules.IsInvertible X.sheaf.obj
    (_root_.structureSheaf X.sheaf).property L]
  [∀ x : X, IsLocalRing (X.presheaf.stalk x)]

/-- Multiplication by a global section restricts to an isomorphism on every open inside its
nonvanishing locus, for restriction along the open-image functor of that open. -/
theorem isIso_restrict_unitHomEquiv_symm (s : L.sections) {W : Opens (X : TopCat)}
    (hW : W ≤ DCAG.NonvanishingTrivialize.nonvanishingOpen X L s) :
    IsIso ((whiskerRestriction
        (J' := Opens.grothendieckTopology ((Opens.toTopCat (X : TopCat)).obj W))
        X.sheaf.obj (_root_.structureSheaf X.sheaf).property
        W.isOpenEmbedding.functor).map (L.unitHomEquiv.symm s)) := by
  refine isIso_whiskerRestriction_map_of_bijective_app X.sheaf.obj
    (_root_.structureSheaf X.sheaf).property W.isOpenEmbedding.functor _ fun V ↦ ?_
  have hfun : (fun m : (SheafOfModules.unit (_root_.structureSheaf X.sheaf)).val.obj
      (op (W.isOpenEmbedding.functor.obj V)) =>
        (L.unitHomEquiv.symm s).val.app (op (W.isOpenEmbedding.functor.obj V)) m) =
      fun a : X.presheaf.obj (op (W.isOpenEmbedding.functor.obj V)) ↦
        a • s.eval (op (W.isOpenEmbedding.functor.obj V)) :=
    funext fun a ↦
      DCAG.NonvanishingTrivialize.unitHomEquiv_symm_app s
        (W.isOpenEmbedding.functor.obj V) a
  exact Eq.mpr (congrArg Function.Bijective hfun)
    (DCAG.NonvanishingTrivialize.bijective_smul s
      ((ExtensionByZeroModules.imF_le W V).trans hW))

variable [((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
  ⟨X.sheaf.obj, Presheaf.isSheaf_of_isSheaf_comp _ X.sheaf.obj (forget₂ CommRingCat RingCat)
    (_root_.structureSheaf X.sheaf).property⟩).flip.obj L).IsEquivalence]

/-- For an arbitrary module `ℱ`, an arbitrary natural number `n` and every open `W` inside the
nonvanishing locus of `s`, the map `Γ(W, ℱ) → Γ(W, ℱ ⊗ L ^⊗ n)`, `t ↦ t ⊗ (sⁿ)|_W`, is bijective. -/
theorem bijective_sectionPowerAction_app (s : L.sections) {W : Opens (X : TopCat)}
    (hW : W ≤ DCAG.NonvanishingTrivialize.nonvanishingOpen X L s)
    (F : SheafOfModules.{u} (_root_.structureSheaf X.sheaf)) (n : ℕ) :
    Function.Bijective fun t : F.val.obj (op W) ↦
      (sectionPowerAction X.sheaf.obj (_root_.structureSheaf X.sheaf).property L F n
        (sectionPowerHom X.sheaf.obj (_root_.structureSheaf X.sheaf).property L s n)).val.app
          (op W) t := by
  have hiso : IsIso ((whiskerRestriction
      (J' := Opens.grothendieckTopology ((Opens.toTopCat (X : TopCat)).obj W))
      X.sheaf.obj (_root_.structureSheaf X.sheaf).property W.isOpenEmbedding.functor).map
        (sectionPowerAction X.sheaf.obj (_root_.structureSheaf X.sheaf).property L F n
          (sectionPowerHom X.sheaf.obj (_root_.structureSheaf X.sheaf).property L s n))) :=
    isIso_whiskerRestriction_map_sectionPowerAction X.sheaf.obj
      (_root_.structureSheaf X.sheaf).property W.isOpenEmbedding.functor L s
      (isIso_restrict_unitHomEquiv_symm X L s hW) F n
  have hobj : Function.Bijective
      fun t : F.val.obj (op (W.isOpenEmbedding.functor.obj ⊤)) ↦
        (sectionPowerAction X.sheaf.obj (_root_.structureSheaf X.sheaf).property L F n
          (sectionPowerHom X.sheaf.obj (_root_.structureSheaf X.sheaf).property L s n)).val.app
            (op (W.isOpenEmbedding.functor.obj ⊤)) t :=
    bijective_val_app_of_isIso _ hiso
      (op (⊤ : Opens ((Opens.toTopCat (X : TopCat)).obj W)))
  rwa [Opens.isOpenEmbedding_obj_top W] at hobj

end RingedSpace

end DCAG.InverseSection

end
