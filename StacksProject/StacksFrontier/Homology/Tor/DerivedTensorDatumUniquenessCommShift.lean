/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.CategoryTheory.Shift.DetectingCommShift
public import StacksFrontier.Homology.Tor.DerivedTensorDatumUniqueness

/-!
# The comparison of two derived tensor product data over a ring commutes with the shifts

Let `R` be a commutative ring and `T`, `T'` two derived tensor product data on `D(R)`
(`CochainComplex.DerivedTensor.DerivedTensorProduct`, Stacks 064M), identified by the unique
natural isomorphism `tensorIso T T'` of their bifunctors carrying the K-flat comparisons of the
one to those of the other.  Each datum carries a commutation `commShift₂` of its bifunctor with
the shifts in both variables, and its K-flat comparison commutes with those shifts and with
Mathlib's commutation of the total tensor complex with the shifts.  This file proves that the
identification commutes with the shifts.

## Main definitions

* `CochainComplex.DerivedTensor.DerivedTensorProduct.comparisonSecondNatTrans`,
  `comparisonFirstNatTrans`: the K-flat comparison at a fixed K-flat factor, as a natural
  transformation of functors on the K-flat complexes.

## Main results

* `CochainComplex.DerivedTensor.DerivedTensorProduct.tensorIso_hom_commShift₂Int`: **the
  comparison of two data commutes with the shifts in both variables.**

## References

* [Stacks Project, Tag 064M](https://stacks.math.columbia.edu/tag/064M)
* [Stacks Project, Tag 0FNG](https://stacks.math.columbia.edu/tag/0FNG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace CochainComplex.DerivedTensor.DerivedTensorProduct

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]

/-- An equation between composites, from a naturality square and a relation through an
isomorphism. -/
private theorem comp_eq_of_naturality {D : Type*} [Category D] {X₀ X₁ X₂ Y₀ Y₁ Z₀ Z₁ W : D}
    {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {binv : X₂ ⟶ X₁} {t : X₂ ⟶ W} {s : W ⟶ Z₁}
    {c₁ : X₀ ⟶ Y₀} {g : Y₀ ⟶ Y₁} {c₂ : X₁ ⟶ Y₁} {k : Y₁ ⟶ Z₀} {q : Z₀ ⟶ Z₁}
    (hnat : c₁ ≫ g = a ≫ c₂) (h : binv ≫ c₂ ≫ k ≫ q = t ≫ s) (hb : b ≫ binv = 𝟙 _) :
    a ≫ b ≫ t ≫ s = c₁ ≫ g ≫ k ≫ q := by
  rw [reassoc_of% hnat, ← h, reassoc_of% hb]

/-- The K-flat comparison of a datum at a fixed K-flat first factor `K`, as a natural
transformation `Q(-) ↦ K ⊗^L Q(-) ⟶ Q(K ⊗ -)` of functors on the K-flat complexes. -/
def comparisonSecondNatTrans (T : DerivedTensorProduct R) (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : K.KFlat) :
    KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} R)) ⋙
        T.tensor.obj (DerivedCategory.Q.obj K) ⟶
      (KFlatBifunctor.kFlatComplexes (curriedTensor (ModuleCat.{u} R))).ι ⋙
        ((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K ⋙ DerivedCategory.Q) where
  app L := (T.comparison K L.1 hK L.2).hom
  naturality {L L'} g := by
    have h := T.comparison_naturality (𝟙 K) g.hom hK hK L.2 L'.2
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    exact h

/-- The K-flat comparison at a fixed first factor commutes with the shifts: this is the field
`comparison_commShift_right`. -/
instance commShift_comparisonSecondNatTrans (T : DerivedTensorProduct R)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat) :
    NatTrans.CommShift (comparisonSecondNatTrans T K hK) ℤ := ⟨fun n => by
  ext L
  have h := T.comparison_commShift_right K L.1 hK L.2 n
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.commShiftIso_comp_hom_app, comparisonSecondNatTrans]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at h ⊢
  have hnat := T.comparison_naturality (𝟙 K) ((Functor.commShiftIso
    (KFlatBifunctor.kFlatComplexes (curriedTensor (ModuleCat.{u} R))).ι n).hom.app L) hK hK
    ((CategoryTheory.shiftFunctor (KFlatBifunctor.kFlatComplexes
      (curriedTensor (ModuleCat.{u} R))).FullSubcategory n).obj L).2
    (CochainComplex.KFlat.kFlat_shift.{u, u} L.1 L.2 n)
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at hnat
  exact comp_eq_of_naturality hnat.symm h ((T.tensor.obj (DerivedCategory.Q.obj K)).mapIso
    ((DerivedCategory.Q.commShiftIso n).app L.obj)).hom_inv_id⟩

/-- The K-flat comparison of a datum at a fixed K-flat second factor `L`, as a natural
transformation `Q(-) ↦ Q(-) ⊗^L L ⟶ Q(- ⊗ L)` of functors on the K-flat complexes. -/
def comparisonFirstNatTrans (T : DerivedTensorProduct R) (L : CochainComplex (ModuleCat.{u} R) ℤ)
    (hL : L.KFlat) :
    KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} R)) ⋙
        T.tensor.flip.obj (DerivedCategory.Q.obj L) ⟶
      (KFlatBifunctor.kFlatComplexes (curriedTensor (ModuleCat.{u} R))).ι ⋙
        ((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.flip.obj L ⋙ DerivedCategory.Q) where
  app K := (T.comparison K.1 L K.2 hL).hom
  naturality {K K'} f := by
    have h := T.comparison_naturality f.hom (𝟙 L) K.2 K'.2 hL hL
    simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h

/-- The K-flat comparison at a fixed second factor commutes with the shifts: this is the field
`comparison_commShift_left`. -/
instance commShift_comparisonFirstNatTrans (T : DerivedTensorProduct R)
    (L : CochainComplex (ModuleCat.{u} R) ℤ) (hL : L.KFlat) :
    NatTrans.CommShift (comparisonFirstNatTrans T L hL) ℤ := ⟨fun n => by
  ext K
  have h := T.comparison_commShift_left K.1 L K.2 hL n
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.commShiftIso_comp_hom_app, comparisonFirstNatTrans]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at h ⊢
  have hnat := T.comparison_naturality ((Functor.commShiftIso
    (KFlatBifunctor.kFlatComplexes (curriedTensor (ModuleCat.{u} R))).ι n).hom.app K) (𝟙 L)
    ((CategoryTheory.shiftFunctor (KFlatBifunctor.kFlatComplexes
      (curriedTensor (ModuleCat.{u} R))).FullSubcategory n).obj K).2
    (CochainComplex.KFlat.kFlat_shift.{u, u} K.1 K.2 n) hL hL
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hnat
  exact comp_eq_of_naturality hnat.symm h ((T.tensor.flip.obj (DerivedCategory.Q.obj L)).mapIso
    ((DerivedCategory.Q.commShiftIso n).app K.obj)).hom_inv_id⟩

/-- The K-flat comparison at a fixed first factor is invertible. -/
instance isIso_comparisonSecondNatTrans (T : DerivedTensorProduct R)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat) :
    IsIso (comparisonSecondNatTrans T K hK) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro L
  exact Iso.isIso_hom (T.comparison K L.1 hK L.2)

/-- The K-flat comparison at a fixed second factor is invertible. -/
instance isIso_comparisonFirstNatTrans (T : DerivedTensorProduct R)
    (L : CochainComplex (ModuleCat.{u} R) ℤ) (hL : L.KFlat) :
    IsIso (comparisonFirstNatTrans T L hL) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  exact Iso.isIso_hom (T.comparison K.1 L K.2 hL)

/-- **The comparison of two data over a ring commutes with the shifts in both variables**, for
the shift coherences `commShift₂` of the two data.  On an image of a K-flat complex in one
variable it is, after restriction to the K-flat complexes in the other, the comparison of the
first datum followed by the inverse of that of the second, both shift-compatible by the fields
`comparison_commShift_left` and `comparison_commShift_right`; it extends to all objects by
naturality, every object being the image of a K-flat complex. -/
theorem tensorIso_hom_commShift₂Int (T T' : DerivedTensorProduct R) :
    NatTrans.CommShift₂Int (tensorIso T T').hom := by
  have := Localization.essSurj (KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} R)))
    (KFlatBifunctor.kFlatComplexQuasiIso (curriedTensor (ModuleCat.{u} R)))
  refine { commShift_app := fun Y₁ ↦ ?_, commShift_flipApp := fun Y₂ ↦ ?_ }
  · obtain ⟨K, p, hK, hp⟩ :=
      OneSided.exists_kFlat_quasiIso (R := R) (DerivedCategory.Q.objPreimage Y₁)
    have : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
    have hK' : K.KFlat := hK
    let e := asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso Y₁
    have hQK : NatTrans.CommShift ((tensorIso T T').hom.app (DerivedCategory.Q.obj K)) ℤ := by
      refine NatTrans.commShift_of_whiskerLeft
        (KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} R))) _ ?_
      have e' : Functor.whiskerLeft (KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} R)))
          ((tensorIso T T').hom.app (DerivedCategory.Q.obj K)) =
          comparisonSecondNatTrans T K hK' ≫ inv (comparisonSecondNatTrans T' K hK') := by
        rw [IsIso.eq_comp_inv]
        ext L
        have hL : L.1.KFlat := L.2
        exact tensorIso_hom_app_app_comp_comparison T T' K L.1 hK' hL
      have : NatTrans.CommShift (asIso (comparisonSecondNatTrans T' K hK')).hom ℤ :=
        inferInstanceAs (NatTrans.CommShift (comparisonSecondNatTrans T' K hK') ℤ)
      rw [e', ← asIso_inv]
      infer_instance
    have : (tensorIso T T').hom.app Y₁ = T.tensor.map e.inv ≫
        (tensorIso T T').hom.app (DerivedCategory.Q.obj K) ≫ T'.tensor.map e.hom := by
      rw [← (tensorIso T T').hom.naturality, ← Category.assoc, ← T.tensor.map_comp,
        Iso.inv_hom_id, T.tensor.map_id, Category.id_comp]
    rw [this]
    infer_instance
  · obtain ⟨L, p, hL, hp⟩ :=
      OneSided.exists_kFlat_quasiIso (R := R) (DerivedCategory.Q.objPreimage Y₂)
    have : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
    have hL' : L.KFlat := hL
    let e := asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso Y₂
    have hQL : NatTrans.CommShift ((tensorIso T T').hom.flipApp (DerivedCategory.Q.obj L)) ℤ := by
      refine NatTrans.commShift_of_whiskerLeft
        (KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} R))) _ ?_
      have e' : Functor.whiskerLeft (KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} R)))
          ((tensorIso T T').hom.flipApp (DerivedCategory.Q.obj L)) =
          comparisonFirstNatTrans T L hL' ≫ inv (comparisonFirstNatTrans T' L hL') := by
        rw [IsIso.eq_comp_inv]
        ext K
        have hK : K.1.KFlat := K.2
        exact tensorIso_hom_app_app_comp_comparison T T' K.1 L hK hL'
      have : NatTrans.CommShift (asIso (comparisonFirstNatTrans T' L hL')).hom ℤ :=
        inferInstanceAs (NatTrans.CommShift (comparisonFirstNatTrans T' L hL') ℤ)
      rw [e', ← asIso_inv]
      infer_instance
    have : (tensorIso T T').hom.flipApp Y₂ = T.tensor.flip.map e.inv ≫
        (tensorIso T T').hom.flipApp (DerivedCategory.Q.obj L) ≫ T'.tensor.flip.map e.hom := by
      ext X
      dsimp
      rw [NatTrans.naturality_assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    rw [this]
    infer_instance

end CochainComplex.DerivedTensor.DerivedTensorProduct
