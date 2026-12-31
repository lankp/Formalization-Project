/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackFlat
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeQuasiCoherent

/-!
# Base change of integral transforms of schemes and of the represented spaces

Let $f_i \colon T_i \to P$, $i = 1, 2$, and $t \colon Q \to P$ be morphisms of schemes of a big fppf
site, and $K$ a complex on $T_1 \times_P T_2$ with quasi-coherent cohomology.  The derived pullback
of $K$ along $t' \colon (T_1 \times_P Q) \times_Q (T_2 \times_P Q) \to T_1 \times_P T_2$ corresponds
to the pullback of the kernel of the represented spaces.  Hence the integral transform of schemes
with kernel $\mathbf{L}(t')^*K$ is an equivalence on $D_{qc}$ if and only if that of the spaces is.

## Main definitions

* `DCAG.IntegralTransform.siteCubeMap`: the morphism $t'$ in the site.

## Main results

* `DCAG.IntegralTransform.nonempty_schemeKernel_siteCubeMap_iso`: the comparison of the
  kernels.
* `DCAG.IntegralTransform.dbCoh_baseChangeKernel_schemeKernel_iff` and
  `DCAG.IntegralTransform.isEquivalenceOn_dqc_fibreTransform_schemeKernel_iff`: the
  comparison of the conditions on the kernel and on the transform.

## References

* [Stacks] Stacks Project, Tags 0D6D and 08DW
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver AlgebraicGeometry.Scheme.Modules
open DCAG.CategoricalPreliminaries DCAG.Openness DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000]
  DCAG.SheafOfModules.Small.isGrothendieckAbelian_sheafOfModules

namespace DCAG.IntegralTransform

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {T₁ T₂ P Q : BigFppfOver B S hS} (f₁ : T₁ ⟶ P) (f₂ : T₂ ⟶ P) (t : Q ⟶ P)

/-- The morphism $t' \colon (T_1 \times_P Q) \times_Q (T_2 \times_P Q) \to T_1 \times_P T_2$ of the
site. -/
def siteCubeMap :
    BigFppfOver.fibreProduct (fibreProductSnd f₁ t) (fibreProductSnd f₂ t) ⟶
      BigFppfOver.fibreProduct f₁ f₂ :=
  (isPullback_fibreProduct f₁ f₂).lift (fibreProductFst _ _ ≫ fibreProductFst f₁ t)
    (fibreProductSnd _ _ ≫ fibreProductFst f₂ t) (by
      rw [Category.assoc, Category.assoc, (isPullback_fibreProduct f₁ t).w,
        (isPullback_fibreProduct f₂ t).w, reassoc_of% (isPullback_fibreProduct
          (fibreProductSnd f₁ t) (fibreProductSnd f₂ t)).w])

/-- The morphism $t'$ is compatible with the projections to $T_1$. -/
@[reassoc (attr := simp)]
theorem siteCubeMap_fst : siteCubeMap f₁ f₂ t ≫ fibreProductFst f₁ f₂ =
    fibreProductFst _ _ ≫ fibreProductFst f₁ t :=
  (isPullback_fibreProduct f₁ f₂).lift_fst _ _ _

/-- The morphism $t'$ is compatible with the projections to $T_2$. -/
@[reassoc (attr := simp)]
theorem siteCubeMap_snd : siteCubeMap f₁ f₂ t ≫ fibreProductSnd f₁ f₂ =
    fibreProductSnd _ _ ≫ fibreProductFst f₂ t :=
  (isPullback_fibreProduct f₁ f₂).lift_snd _ _ _

/-- The identification of the fibre products over `Q` of the spaces represented by the base changes
of `T₁`, `T₂` and of the base changes of the represented spaces. -/
def siteCubeIso :
    pullback (schemeSpaceMap (fibreProductSnd f₁ t)) (schemeSpaceMap (fibreProductSnd f₂ t)) ≅
      pullback (pullback.snd (schemeSpaceMap f₁) (schemeSpaceMap t))
        (pullback.snd (schemeSpaceMap f₂) (schemeSpaceMap t)) :=
  asIso (pullback.map _ _ _ _ (schemeSpaceFibreProductIso f₁ t).hom
    (schemeSpaceFibreProductIso f₂ t).hom (𝟙 _)
    ((Category.comp_id _).trans (IsPullback.isoPullback_hom_snd _).symm)
    ((Category.comp_id _).trans (IsPullback.isoPullback_hom_snd _).symm))

/-- The morphism of spaces represented by `siteCubeMap` is `cubeMap` of the represented
morphisms. -/
theorem schemeSpaceMap_siteCubeMap :
    (schemeSpaceFibreProductIso (fibreProductSnd f₁ t) (fibreProductSnd f₂ t)).inv ≫
        schemeSpaceMap (siteCubeMap f₁ f₂ t) =
      (siteCubeIso f₁ f₂ t).hom ≫ cubeMap (schemeSpaceMap f₁) (schemeSpaceMap f₂)
        (schemeSpaceMap t) ≫ (schemeSpaceFibreProductIso f₁ f₂).inv := by
  have h₁ {T T' R : BigFppfOver B S hS} (a : T ⟶ R) (b : T' ⟶ R) :
      (schemeSpaceFibreProductIso a b).hom ≫ pullback.fst _ _ =
        schemeSpaceMap (fibreProductFst a b) := IsPullback.isoPullback_hom_fst _
  have h₂ {T T' R : BigFppfOver B S hS} (a : T ⟶ R) (b : T' ⟶ R) :
      (schemeSpaceFibreProductIso a b).hom ≫ pullback.snd _ _ =
        schemeSpaceMap (fibreProductSnd a b) := IsPullback.isoPullback_hom_snd _
  rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv]
  apply pullback.hom_ext
  · simp only [Category.assoc, h₁, siteCubeIso, cubeMap, asIso_hom, pullback.lift_fst, pullback.map,
      pullback.lift_fst_assoc, reassoc_of% h₁, ← schemeSpaceMap_comp, siteCubeMap_fst]
  · simp only [Category.assoc, h₂, siteCubeIso, cubeMap, asIso_hom, pullback.lift_snd, pullback.map,
      pullback.lift_snd_assoc, reassoc_of% h₂, h₁, ← schemeSpaceMap_comp, siteCubeMap_snd]

/-- **The derived pullback of a kernel corresponds to the pullback of the kernel of the represented
spaces.** -/
theorem nonempty_schemeKernel_siteCubeMap_iso (K : DerivedCategory
    (pullback ((toScheme B S hS).map f₁) ((toScheme B S hS).map f₂)).Modules) :
    Nonempty (schemeKernel (fibreProductSnd f₁ t) (fibreProductSnd f₂ t)
        ((derivedPullbackModules ((toScheme B S hS).map (siteCubeMap f₁ f₂ t))).obj K) ≅
      (pull (siteCubeIso f₁ f₂ t).hom).obj (baseChangeKernel (schemeSpaceMap f₁)
        (schemeSpaceMap f₂) (schemeSpaceMap t) (schemeKernel f₁ f₂ K))) := by
  let ε := schemeSpaceFibreProductIso (fibreProductSnd f₁ t) (fibreProductSnd f₂ t)
  let X := (schemeAssociated (BigFppfOver.fibreProduct f₁ f₂)).obj K
  refine ⟨(pull ε.inv).mapIso ((representedDerivedPullbackComparisonIso
    (siteCubeMap f₁ f₂ t)).symm.app K) ≪≫
    (BaseChange.pullComp B S hS ε.inv (schemeSpaceMap (siteCubeMap f₁ f₂ t))).symm.app X ≪≫
    eqToIso ?_ ≪≫ (BaseChange.pullComp B S hS _ _).app X ≪≫
    (pull _).mapIso ((BaseChange.pullComp B S hS _ _).app X)⟩
  rw [schemeSpaceMap_siteCubeMap]

variable (K : DerivedCategory
    (pullback ((toScheme B S hS).map f₁) ((toScheme B S hS).map f₂)).Modules)
  (hK : DCAG.Duality.derivedQuasiCoherent
    (Limits.pullback ((toScheme B S hS).map f₁) ((toScheme B S hS).map f₂)) K)

include hK

/-- The derived pullback of `K` is in `D^b_coh` if and only if the pullback of the kernel of the
represented spaces is. -/
theorem dbCoh_baseChangeKernel_schemeKernel_iff
    [IsNoetherian (pullback ((toScheme B S hS).map (fibreProductSnd f₁ t))
      ((toScheme B S hS).map (fibreProductSnd f₂ t)))] :
    DbCoh _ (baseChangeKernel (schemeSpaceMap f₁) (schemeSpaceMap f₂) (schemeSpaceMap t)
        (schemeKernel f₁ f₂ K)) ↔
      boundedCoherentDerived _
        ((derivedPullbackModules ((toScheme B S hS).map (siteCubeMap f₁ f₂ t))).obj K) := by
  obtain ⟨i⟩ := nonempty_schemeKernel_siteCubeMap_iso f₁ f₂ t K
  let e := siteCubeIso f₁ f₂ t
  refine Iff.trans ⟨fun h ↦ (DbCoh _).prop_of_iso i.symm (dbCoh_pull_iso e h), fun h ↦ ?_⟩
    (dbCoh_schemeKernel_iff _ _ _ (isQCohAll_dpull _ hK))
  exact (DbCoh _).prop_of_iso (pullInvPullIso e _)
    (dbCoh_pull_iso e.symm ((DbCoh _).prop_of_iso i h))

/-- **The integral transform of schemes with kernel the derived pullback of `K` is an equivalence on
`D_qc` if and only if the fibre transform of the represented spaces is.** -/
theorem isEquivalenceOn_dqc_fibreTransform_schemeKernel_iff
    [QuasiCompact ((toScheme B S hS).map f₁)] [QuasiSeparated ((toScheme B S hS).map f₁)] :
    IsEquivalenceOn (Dqc _) (Dqc _) (fibreTransform (schemeSpaceMap f₁) (schemeSpaceMap f₂)
        (schemeSpaceMap t) (schemeKernel f₁ f₂ K)) ↔
      IsEquivalenceOn
        (DCAG.Duality.derivedQuasiCoherent
          ((toScheme B S hS).obj (BigFppfOver.fibreProduct f₁ t)))
        (DCAG.Duality.derivedQuasiCoherent
          ((toScheme B S hS).obj (BigFppfOver.fibreProduct f₂ t)))
        (fourierMukai ((toScheme B S hS).map (fibreProductSnd f₁ t))
          ((toScheme B S hS).map (fibreProductSnd f₂ t))
          ((derivedPullbackModules (Y := pullback ((toScheme B S hS).map (fibreProductSnd f₁ t))
            ((toScheme B S hS).map (fibreProductSnd f₂ t)))
              ((toScheme B S hS).map (siteCubeMap f₁ f₂ t))).obj K)) := by
  have : QuasiCompact ((toScheme B S hS).map (fibreProductSnd f₁ t)) :=
    inferInstanceAs (QuasiCompact (pullback.snd ((toScheme B S hS).map f₁) _))
  have : QuasiSeparated ((toScheme B S hS).map (fibreProductSnd f₁ t)) :=
    inferInstanceAs (QuasiSeparated (pullback.snd ((toScheme B S hS).map f₁) _))
  have (X : AlgebraicSpaces B S hS) : (Dqc X).IsClosedUnderIsomorphisms :=
    AlgebraicSpace.instIsClosedUnderIsomorphismsDqc X
  obtain ⟨i⟩ := nonempty_schemeKernel_siteCubeMap_iso f₁ f₂ t K
  refine Iff.trans ?_ (isEquivalenceOn_dqc_transformOver_schemeKernel_iff _ _ _
    (isQCohAll_dpull _ hK))
  exact (ffOrEquivOn_spanTransform_iff true (fun X ↦ Dqc X) (fun _ ↦ inferInstance)
    (fun j _ hE ↦ (dqc_pull_iso_iff j _).2 hE) _ _ _ _ _ _ (schemeSpaceFibreProductIso f₁ t)
    (schemeSpaceFibreProductIso f₂ t) (siteCubeIso f₁ f₂ t) (pullback.lift_fst _ _ _).symm
    (pullback.lift_snd _ _ _).symm i).symm

end DCAG.IntegralTransform
