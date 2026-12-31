/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedTheta.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Internal Hom and dualizable objects

In a monoidal category an internal Hom `H = [M, -]` is a right adjoint of `- ⊗ M`.

## Main definitions

* `CategoryTheory.MonoidalCategory.tensorHomStrength`: the map `K ⊗ [M, L] ⟶ [M, K ⊗ L]`.
* `CategoryTheory.MonoidalCategory.ihomEvaluation`: the map `[J, I] ⊗ K ⟶ [[K, J], I]`.

## Main results

The first map is an isomorphism if `M` or `K` has a dual, the second if `K` has one.
-/

@[expose] public section

namespace CategoryTheory.MonoidalCategory

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The map `K ⊗ [M, L] ⟶ [M, K ⊗ L]`, the transpose of evaluation at `M`. -/
def tensorHomStrength {M : C} {H : C ⥤ C} (a : tensorRight M ⊣ H) (K L : C) :
    K ⊗ H.obj L ⟶ H.obj (K ⊗ L) :=
  a.homEquiv _ (K ⊗ L) ((α_ K (H.obj L) M).hom ≫ K ◁ a.counit.app L)

/-- If `M` has a dual `N`, then `[M, X] = X ⊗ N`, and evaluation is that of the dual. -/
private lemma rightAdjointUniq_counit {M N : C} [ExactPairing M N] {H : C ⥤ C}
    (a : tensorRight M ⊣ H) (X : C) :
    ((tensorRightAdjunction M N).rightAdjointUniq a).hom.app X ▷ M ≫ a.counit.app X =
      (α_ X N M).hom ≫ X ◁ ε_ M N ≫ (ρ_ X).hom := by
  refine ((tensorRightAdjunction M N).rightAdjointUniq_hom_app_counit a X).trans ?_
  change (𝟙 (X ⊗ N)) ▷ M ≫ _ = _
  simp

/-- `K ⊗ [M, L] ⟶ [M, K ⊗ L]` is an isomorphism if `M` has a dual. -/
theorem isIso_tensorHomStrength_of_source {M N : C} [ExactPairing M N] {H : C ⥤ C}
    (a : tensorRight M ⊣ H) (K L : C) : IsIso (tensorHomStrength a K L) := by
  let e := (tensorRightAdjunction M N).rightAdjointUniq a
  have hh : K ◁ e.hom.app L ≫ tensorHomStrength a K L = (α_ K L N).inv ≫ e.hom.app (K ⊗ L) := by
    apply (a.homEquiv _ _).symm.injective
    rw [tensorHomStrength, a.homEquiv_naturality_left_symm, a.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply, a.homEquiv_counit]
    change (K ◁ e.hom.app L) ▷ M ≫ _ = (α_ K L N).inv ▷ M ≫ e.hom.app (K ⊗ L) ▷ M ≫ _
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, rightAdjointUniq_counit a,
      rightAdjointUniq_counit a]
    monoidal
  exact IsIso.of_isIso_fac_left (h := (α_ K L N).inv ≫ e.hom.app (K ⊗ L)) hh

/-- `K ⊗ [M, L] ⟶ [M, K ⊗ L]` is an isomorphism if `K` has a dual. -/
theorem isIso_tensorHomStrength_of_tensor {K N : C} [ExactPairing K N] {M : C} {H : C ⥤ C}
    (a : tensorRight M ⊣ H) (L : C) : IsIso (tensorHomStrength a K L) := by
  let E (X : C) : (X ⟶ K ⊗ H.obj L) ≃ (X ⟶ H.obj (K ⊗ L)) :=
    (tensorLeftHomEquiv X K N (H.obj L)).symm.trans <| (a.homEquiv (N ⊗ X) L).symm.trans <|
      (Iso.homCongr (α_ N X M) (Iso.refl L)).trans <|
        (tensorLeftHomEquiv (X ⊗ M) K N L).trans (a.homEquiv X (K ⊗ L))
  have hE (X : C) (f : X ⟶ K ⊗ H.obj L) : E X f = f ≫ tensorHomStrength a K L := by
    apply (a.homEquiv _ _).symm.injective
    apply (tensorLeftHomEquiv (X ⊗ M) K N L).symm.injective
    rw [tensorHomStrength, a.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
    refine ((congrArg _ (Equiv.symm_apply_apply _ _)).trans (Equiv.symm_apply_apply _ _)).trans ?_
    rw [Iso.homCongr_apply, a.homEquiv_counit, Iso.refl_hom, Category.comp_id]
    let c : H.obj L ⊗ M ⟶ L := a.counit.app L
    change (α_ N X M).inv ≫ (N ◁ f ≫ (α_ N K _).inv ≫ ε_ K N ▷ _ ≫ (λ_ _).hom) ▷ M ≫ c =
      N ◁ (f ▷ M ≫ (α_ K _ M).hom ≫ K ◁ c) ≫ (α_ N K L).inv ≫ ε_ K N ▷ L ≫ (λ_ L).hom
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    monoidal
  exact (isIso_iff_yoneda_map_bijective _).2 fun X ↦ by simpa only [← hE] using (E X).bijective

/-- The map `[J, I] ⊗ K ⟶ [[K, J], I]`, the transpose of evaluation at `K` followed by evaluation at
`J`. -/
def ihomEvaluation [BraidedCategory C] {J K : C} {HJ HK G : C ⥤ C} (aJ : tensorRight J ⊣ HJ)
    (aK : tensorRight K ⊣ HK) (aG : tensorRight (HK.obj J) ⊣ G) (I : C) :
    HJ.obj I ⊗ K ⟶ G.obj I :=
  aG.homEquiv _ _ ((α_ _ _ _).hom ≫ HJ.obj I ◁ ((β_ _ _).hom ≫ aK.counit.app J) ≫
    aJ.counit.app I)

/-- For a dual `N` of `K`, both ways to pair `K` with `N` in `K ⊗ (J ⊗ N)` agree. -/
private lemma braiding_evaluation [SymmetricCategory C] (J : C) {K N : C} [ExactPairing K N] :
    (β_ K (J ⊗ N)).hom ≫ (α_ J N K).hom ≫ J ◁ ε_ K N ≫ (ρ_ J).hom =
      K ◁ (β_ J N).hom ≫ (α_ K N J).inv ≫ ((β_ K N).hom ≫ ε_ K N) ▷ J ≫ (λ_ J).hom := by
  have hr : (λ_ J).hom = (β_ (𝟙_ C) J).hom ≫ (ρ_ J).hom := by simp
  rw [hr, BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp]

/-- `[J, I] ⊗ K ⟶ [[K, J], I]` is an isomorphism if `K` has a dual. -/
theorem isIso_ihomEvaluation [SymmetricCategory C] {J K N : C} [ExactPairing K N]
    {HJ HK G : C ⥤ C} (aJ : tensorRight J ⊣ HJ) (aK : tensorRight K ⊣ HK)
    (aG : tensorRight (HK.obj J) ⊣ G) (I : C) : IsIso (ihomEvaluation aJ aK aG I) := by
  let := BraidedCategory.exactPairing_swap K N
  let e : J ⊗ N ≅ HK.obj J := ((tensorRightAdjunction K N).rightAdjointUniq aK).app J
  have he : e.hom ▷ K ≫ aK.counit.app J = _ := rightAdjointUniq_counit aK J
  let E (X : C) : (X ⟶ HJ.obj I ⊗ K) ≃ (X ⟶ G.obj I) :=
    (tensorRightHomEquiv X N K (HJ.obj I)).symm.trans <|
      ((aJ.homEquiv (X ⊗ N) I).symm.trans <|
        (Iso.homCongr ((α_ X N J) ≪≫ whiskerLeftIso X ((β_ N J) ≪≫ e)) (Iso.refl I)).trans <|
          aG.homEquiv X I)
  have hE (X : C) (f : X ⟶ HJ.obj I ⊗ K) : E X f = f ≫ ihomEvaluation aJ aK aG I := by
    apply (aG.homEquiv _ _).symm.injective
    rw [aG.homEquiv_naturality_left_symm, ihomEvaluation, Equiv.symm_apply_apply,
      ← cancel_epi (X ◁ e.hom)]
    simp only [E, Equiv.trans_apply, Equiv.symm_apply_apply, Iso.homCongr_apply, Iso.trans_inv,
      whiskerLeftIso_inv, Iso.refl_hom, Category.comp_id, Category.assoc, whiskerLeft_comp]
    rw [whiskerLeft_hom_inv_assoc, aJ.homEquiv_counit]
    change _ = X ◁ e.hom ≫ f ▷ HK.obj J ≫ _
    rw [whisker_exchange_assoc, associator_naturality_right_assoc]
    have h := braiding_evaluation J (K := K) (N := N)
    change _ = K ◁ (β_ J N).hom ≫ (α_ K N J).inv ≫ ε_ N K ▷ J ≫ (λ_ J).hom at h
    rw [← he, ← BraidedCategory.braiding_naturality_right_assoc] at h
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc, h,
      whiskerLeft_comp_assoc, ← associator_naturality_right_assoc, ← whisker_exchange_assoc]
    change X ◁ (β_ N J).inv ≫ (α_ X N J).inv ≫ (f ▷ N ≫ (α_ _ _ _).hom ≫ _ ◁ ε_ N K ≫
      (ρ_ _).hom) ▷ J ≫ aJ.counit.app I = _
    rw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
    simp only [comp_whiskerRight, Category.assoc, whiskerLeft_comp]
    monoidal
  exact (isIso_iff_yoneda_map_bijective _).2 fun X ↦ by
    simpa only [← hE] using (E X).bijective

end CategoryTheory.MonoidalCategory
