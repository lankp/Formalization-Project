/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormula/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra

/-!
# The projection formula for a closed immersion

Let `f : Z ⟶ X` be a morphism of ringed spaces, `𝒢` a module on `Z` and `ℋ` a module on `X`.  There
is a canonical morphism `f_* 𝒢 ⊗ ℋ ⟶ f_*(𝒢 ⊗ f^* ℋ)`.  It is an isomorphism if `f` is a
homeomorphism onto a closed subset with surjective comorphism of structure sheaves, in particular
for a closed immersion of schemes.

## Main definitions

* `CategoryTheory.adjunctionTensorMap`: the canonical morphism for an adjunction between categories
  with bifunctors.
* `DCAG.AffineProjectionFormula.projectionFormulaMap`: the canonical morphism for a morphism of
  ringed spaces.
* `DCAG.AffineProjectionFormula.projectionFormulaIso`,
  `DCAG.AffineProjectionFormula.closedImmersionProjectionFormulaIso`: the isomorphisms.

## Main results

* `DCAG.AffineProjectionFormula.projectionFormulaMap_natural`: the canonical morphism is natural in
  both modules.
* `DCAG.AffineProjectionFormula.isIso_projectionFormulaMap`: it is an isomorphism for a closed
  immersion.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public noncomputable section

attribute [local implicit_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf TopCat.Presheaf.IsSheaf
  DCAG.SheafOfModules.Tensor.ringSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open DCAG.RingedSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace
open scoped TensorProduct
open scoped CategoryTheory.Prod

namespace DCAG.AffineProjectionFormula

universe u

/-! ### The counit of a fully faithful right adjoint -/

section Counit

variable {C : Type*} {D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}

end Counit

/-! ### The canonical map, abstractly

An adjunction `L ⊣ R`, a bifunctor `A` on the base of `R`, a bifunctor `B` on its target and a
comparison `α : A ⋙ L ⟶ L × L ⋙ B` determine a map `A(R G, H) ⟶ R (B(G, L H))`.  Both naturality
statements of the projection formula are instances of the two lemmas proved here. -/

section Abstract

variable {C : Type*} {D : Type*} [Category C] [Category D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B)

end Abstract

/-! ### Annihilation of a tensor product -/

section Annihilator

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}

/-- If a section `a` of the structure sheaf over `U` annihilates the sections of `M` over every open
contained in `U`, then its germ at a point of `U` annihilates the stalk of `M`. -/
lemma ringGerm_smul_eq_zero (M : SheafOfModules.{u} (structureSheafRing X))
    (U : Opens X.carrier) (a : X.presheaf.obj (op U)) (p : X.carrier) (hp : p ∈ U)
    (hM : ∀ (V : Opens X.carrier) (hVU : V ≤ U) (m : M.val.obj (op V)),
      (X.presheaf.map (homOfLE hVU).op a) • m = 0)
    (m : grpStalk X M.val p) :
    ringGerm X p U hp a • m = 0 := by
  have key : ∀ (V : Opens X.carrier) (hpV : p ∈ V) (hVU : V ≤ U) (tV : M.val.obj (op V)),
      ringGerm X p V hpV ((X.presheaf.map (homOfLE hVU).op) a) •
        grpGerm X M.val p V hpV tV = 0 := by
    intro V hpV hVU tV
    rw [← stalkModule_germ_smul, hM V hVU, map_zero]
  obtain ⟨W, hpW, t, ht⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := X.carrier) M.val.presheaf m
  have ht' : grpGerm X M.val p W hpW t = m := ht
  subst ht'
  have hpV : p ∈ W ⊓ U := ⟨hpW, hp⟩
  have hVW : W ⊓ U ≤ W := inf_le_left
  have hVU : W ⊓ U ≤ U := inf_le_right
  have e1 : grpGerm X M.val p (W ⊓ U) hpV ((M.val.map (homOfLE hVW).op) t)
      = grpGerm X M.val p W hpW t :=
    TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) M.val.presheaf
      (homOfLE hVW) p hpV t
  have e2 : ringGerm X p (W ⊓ U) hpV ((X.presheaf.map (homOfLE hVU).op) a)
      = ringGerm X p U hp a :=
    TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hVU) p hpV a
  have h3 := key (W ⊓ U) hpV hVU ((M.val.map (homOfLE hVW).op) t)
  rw [e1, e2] at h3
  exact h3

/-- A section of the structure sheaf which annihilates the left factor annihilates the tensor
product. -/
lemma smul_tensorSheaf_eq_zero (M N : SheafOfModules.{u} (structureSheafRing X))
    (U : Opens X.carrier) (a : X.presheaf.obj (op U))
    (hM : ∀ (V : Opens X.carrier) (hVU : V ≤ U) (m : M.val.obj (op V)),
      (X.presheaf.map (homOfLE hVU).op a) • m = 0)
    (s : ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (M)).obj
      (N))).val.obj (op U)) :
    a • s = 0 := by
  refine DCAG.RingedSpace.section_ext_grpGerm
    ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (M)).obj (N)))
    U _ 0 ?_
  intro p hp
  have hten : ∀ y : (grpStalk X M.val p) ⊗[ringStalk X p] (grpStalk X N.val p),
      ringGerm X p U hp a • y = 0 := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul m n =>
        rw [TensorProduct.smul_tmul', ringGerm_smul_eq_zero M U a p hp hM m,
          TensorProduct.zero_tmul]
    | add y₁ y₂ h₁ h₂ => rw [smul_add, h₁, h₂, add_zero]
  rw [map_zero, stalkModule_germ_smul]
  refine (tensorStalkIso X p M N).injective ?_
  rw [map_smul, map_zero]
  exact hten _

end Annihilator

/-! ### The projection-formula map for a morphism of ringed spaces -/

section Map

variable {Z X : AlgebraicGeometry.RingedSpace.{u, u}} (f : Z ⟶ X)

/-- The canonical morphism `f_* 𝒢 ⊗ ℋ ⟶ f_*(𝒢 ⊗ f^* ℋ)` of a morphism of ringed spaces. -/
def projectionFormulaMap (G : SheafOfModules.{u} (structureRingSheaf Z))
    (H : SheafOfModules.{u} (structureRingSheaf X)) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf))).obj
        ((pushforwardFunctor f).obj G, H) ⟶
      (pushforwardFunctor f).obj
        (((Functor.uncurry.obj
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf))).obj
            (G, (pullbackFunctor f).obj H)) :=
  adjunctionTensorMap (pullbackAdjunction f)
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)))
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)))
    (comparisonNatTrans f) G H

/-- The canonical morphism in terms of the unit of `f^* ⊣ f_*`. -/
lemma projectionFormulaMap_eq_unit_comp (G : SheafOfModules.{u} (structureRingSheaf Z))
    (H : SheafOfModules.{u} (structureRingSheaf X)) :
    projectionFormulaMap f G H =
      (pullbackAdjunction f).unit.app
          (((Functor.uncurry.obj
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf))).obj
              ((pushforwardFunctor f).obj G, H)) ≫
        (pushforwardFunctor f).map
          ((comparisonNatTrans f).app ((pushforwardFunctor f).obj G, H) ≫
            ((Functor.uncurry.obj
              (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf))).map
              ((pullbackAdjunction f).counit.app G ×ₘ 𝟙 ((pullbackFunctor f).obj H))) :=
  adjunctionTensorMap_eq_unit_comp _ _ _ _ G H

/-- The canonical morphism is natural in both modules. -/
@[reassoc]
lemma projectionFormulaMap_natural {G G' : SheafOfModules.{u} (structureRingSheaf Z)}
    {H H' : SheafOfModules.{u} (structureRingSheaf X)} (g : G ⟶ G') (k : H ⟶ H') :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf))).map
        ((pushforwardFunctor f).map g ×ₘ k) ≫
        projectionFormulaMap f G' H' =
      projectionFormulaMap f G H ≫
        (pushforwardFunctor f).map
          (((Functor.uncurry.obj
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf))).map
              (g ×ₘ (pullbackFunctor f).map k)) :=
  adjunctionTensorMap_natural _ _ _ _ g k

/-- The unit of `f^* ⊣ f_*` tensored with `ℋ`, followed by the canonical morphism, is adjoint to the
comparison of the inverse image of a tensor product with the tensor product of the inverse images.
-/
lemma projectionFormulaMap_natural_unit (F H : SheafOfModules.{u} (structureRingSheaf X)) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf))).map
        ((pullbackAdjunction f).unit.app F ×ₘ 𝟙 H) ≫
        projectionFormulaMap f ((pullbackFunctor f).obj F) H =
      (pullbackAdjunction f).homEquiv _ _ ((comparisonNatTrans f).app (F, H)) :=
  adjunctionTensorMap_unit _ _ _ _ F H

end Map

/-! ### Invertibility for a closed quotient morphism -/

section ClosedQuotient

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- The unit of `f^* ⊣ f_*` at `f_* 𝒢 ⊗ ℋ` is an isomorphism. -/
theorem isIso_unit_app_tensorSheaf (G : SheafOfModules.{u} (structureRingSheaf S.Z))
    (H : SheafOfModules.{u} (structureRingSheaf S.X)) :
    IsIso ((pullbackAdjunction S.i).unit.app
      (((Functor.uncurry.obj
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} S.X.sheaf))).obj
          ((pushforwardFunctor S.i).obj G, H))) := by
  let : (modulePushforward S.i).Full := S.full_modulePushforward
  let : (modulePushforward S.i).Faithful := S.faithful_modulePushforward
  have hpush := (S.modulePushforward_essImage_iff ((modulePushforward S.i).obj G)).mp
    ⟨G, ⟨Iso.refl _⟩⟩
  refine (Adjunction.isIso_unit_app_iff_mem_essImage
    (modulePullbackPushforwardAdjunction S.i)).mpr ?_
  refine (S.modulePushforward_essImage_iff _).mpr ?_
  intro U a ha m
  exact smul_tensorSheaf_eq_zero ((pushforwardFunctor S.i).obj G) H U a
    (fun V hVU m => hpush V _ (S.map_mem_kernelIdeal (homOfLE hVU).op a ha) m) m

/-- The canonical morphism `f_* 𝒢 ⊗ ℋ ⟶ f_*(𝒢 ⊗ f^* ℋ)` is an isomorphism. -/
theorem isIso_projectionFormulaMap (G : SheafOfModules.{u} (structureRingSheaf S.Z))
    (H : SheafOfModules.{u} (structureRingSheaf S.X)) :
    IsIso (projectionFormulaMap S.i G H) := by
  let : (pushforwardFunctor S.i).Full := S.full_modulePushforward
  let : (pushforwardFunctor S.i).Faithful := S.faithful_modulePushforward
  have hunit := isIso_unit_app_tensorSheaf S G H
  have hcounit : IsIso ((pullbackAdjunction S.i).counit.app G) :=
    inferInstance
  have hprod : IsIso ((pullbackAdjunction S.i).counit.app G ×ₘ
      𝟙 ((pullbackFunctor S.i).obj H)) :=
    ((asIso ((pullbackAdjunction S.i).counit.app G)).prod
      (Iso.refl ((pullbackFunctor S.i).obj H))).isIso_hom
  rw [projectionFormulaMap_eq_unit_comp]
  infer_instance

/-- The isomorphism `f_* 𝒢 ⊗ ℋ ≅ f_*(𝒢 ⊗ f^* ℋ)`. -/
def projectionFormulaIso (G : SheafOfModules.{u} (structureRingSheaf S.Z))
    (H : SheafOfModules.{u} (structureRingSheaf S.X)) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} S.X.sheaf))).obj
        ((pushforwardFunctor S.i).obj G, H) ≅
      (pushforwardFunctor S.i).obj
        (((Functor.uncurry.obj
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} S.Z.sheaf))).obj
            (G, (pullbackFunctor S.i).obj H)) :=
  haveI := isIso_projectionFormulaMap S G H
  asIso (projectionFormulaMap S.i G H)

/-- The morphism of `projectionFormulaIso` is `projectionFormulaMap`. -/
@[simp]
lemma projectionFormulaIso_hom (G : SheafOfModules.{u} (structureRingSheaf S.Z))
    (H : SheafOfModules.{u} (structureRingSheaf S.X)) :
    (projectionFormulaIso S G H).hom = projectionFormulaMap S.i G H := rfl

end ClosedQuotient

/-! ### Closed immersions of schemes -/

section Scheme

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]

/-- For a closed immersion of schemes `i : Z ⟶ X`, the isomorphism `i_* 𝒢 ⊗ ℋ ≅ i_*(𝒢 ⊗ i^* ℋ)`. -/
def closedImmersionProjectionFormulaIso
    (G : SheafOfModules.{u} (structureRingSheaf Z.toRingedSpace))
    (H : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf))).obj
        ((pushforwardFunctor i.toLRSHom.toShHom).obj G, H) ≅
      (pushforwardFunctor i.toLRSHom.toShHom).obj
        (((Functor.uncurry.obj
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf))).obj
          (G, (pullbackFunctor i.toLRSHom.toShHom).obj H)) :=
  projectionFormulaIso (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i) G H

/-- The morphism of `closedImmersionProjectionFormulaIso` is the canonical one. -/
@[simp]
lemma closedImmersionProjectionFormulaIso_hom
    (G : SheafOfModules.{u} (structureRingSheaf Z.toRingedSpace))
    (H : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :
    (closedImmersionProjectionFormulaIso i G H).hom =
      projectionFormulaMap i.toLRSHom.toShHom G H := rfl

/-- The isomorphism `closedImmersionProjectionFormulaIso` is compatible with the unit of `i^* ⊣ i_*`
tensored with `ℋ`. -/
lemma closedImmersionProjectionFormulaIso_hom_natural_unit
    (F H : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf))).map
          ((pullbackAdjunction i.toLRSHom.toShHom).unit.app F ×ₘ 𝟙 H) ≫
        (closedImmersionProjectionFormulaIso i
          ((pullbackFunctor i.toLRSHom.toShHom).obj F) H).hom =
      (pullbackAdjunction i.toLRSHom.toShHom).homEquiv _ _
        ((comparisonNatTrans i.toLRSHom.toShHom).app (F, H)) :=
  projectionFormulaMap_natural_unit i.toLRSHom.toShHom F H

end Scheme

end DCAG.AffineProjectionFormula

end
