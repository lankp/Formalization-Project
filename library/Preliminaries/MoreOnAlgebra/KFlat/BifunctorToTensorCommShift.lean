/-
Added to AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316, by Pat Lank:
StacksFrontier/Homology/KFlat/BifunctorToTensorCommShift.lean
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Preliminaries.Categories.Shift.DetectingCommShiftResolution
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorComparisonOneVariable
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedComparison
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorToTotalComplex

/-!
# The canonical map to the total complex commutes with the shifts

Let `F : A ⥤ B ⥤ D` be an additive bifunctor between abelian categories whose total complexes exist.
The canonical map `F^L(QK, QL) ⟶ Q(Tot(F(K, L)))` commutes with the shift in each variable.

## Main definitions

* `CochainComplex.KFlatBifunctor.toTensorSecond`: the canonical map at a fixed first complex
  `K`, as a natural transformation in the second complex.
* `CochainComplex.KFlatBifunctor.toTensorFirst`: the canonical map at a fixed second complex
  `L`, as a natural transformation in the first complex.

## Main results

* `CochainComplex.KFlatBifunctor.toTensorSecond_commShift`: the canonical map commutes with
  the shift in the second variable, for every complex `K`.
* `CochainComplex.KFlatBifunctor.toTensorFirst_commShift`: the canonical map commutes with the
  shift in the first variable, for every complex `L`.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace CochainComplex.KFlatBifunctor

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Abelian A] [Abelian B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory D]
  [(kFlatQLeft F).IsLocalization (kFlatQuasiIsoLeft F)]
  [(kFlatQ F).IsLocalization (kFlatQuasiIso F)]
  (hres : ∀ G : CochainComplex B ℤ, ∃ (P : CochainComplex B ℤ) (f : P ⟶ G),
    KFlat F P ∧ QuasiIso f)

/-- The canonical map from the derived bifunctor to the total complex at a fixed first complex `K`,
as a natural transformation in the second complex: its component at `L` is
`CochainComplex.KFlatBifunctor.toTensor F hres K L : F^L(QK, QL) ⟶ Q(Tot(F(K, L)))`. -/
def toTensorSecond (K : CochainComplex A ℤ) :
    DerivedCategory.Q ⋙ (derivedBifunctor F).obj (DerivedCategory.Q.obj K) ⟶
      (totalBifunctor F).obj K ⋙ DerivedCategory.Q where
  app L := toTensor F hres K L
  naturality L L' g := by
    have h := toTensor_naturality' F hres (𝟙 K) g
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    simpa using h

/-- The components of `toTensorSecond` are the canonical maps. -/
@[simp]
theorem toTensorSecond_app (K : CochainComplex A ℤ) (L : CochainComplex B ℤ) :
    (toTensorSecond F hres K).app L = toTensor F hres K L := rfl

/-- The canonical map from the derived bifunctor to the total complex at a fixed second complex `L`,
as a natural transformation in the first complex: its component at `K` is
`CochainComplex.KFlatBifunctor.toTensor F hres K L`. -/
def toTensorFirst (L : CochainComplex B ℤ) :
    DerivedCategory.Q ⋙ (derivedBifunctor F).flip.obj (DerivedCategory.Q.obj L) ⟶
      (totalBifunctor F).flip.obj L ⋙ DerivedCategory.Q where
  app K := toTensor F hres K L
  naturality K K' f := by
    have h := toTensor_naturality' F hres f (𝟙 L)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
    simpa using h

/-- The components of `toTensorFirst` are the canonical maps. -/
@[simp]
theorem toTensorFirst_app (L : CochainComplex B ℤ) (K : CochainComplex A ℤ) :
    (toTensorFirst F hres L).app K = toTensor F hres K L := rfl

/-- The canonical map at a left K-flat `K`, restricted to the K-flat complexes, commutes with the
shift: it is the K-flat comparison `comparisonSecond`, up to the associator of the composite of
the inclusion, `Q` and the derived bifunctor. -/
theorem toTensorSecond_whiskerLeft_commShift (K : CochainComplex A ℤ) (hK : KFlatLeft F K) :
    NatTrans.CommShift (Functor.whiskerLeft (kFlatComplexes F).ι (toTensorSecond F hres K)) ℤ := by
  have := comparisonSecond_commShift F K hK
  refine NatTrans.commShift_of_eq_conj (Functor.associator _ _ _).symm (Iso.refl _)
    (comparisonSecond F K hK).hom ?_
  ext L
  simp only [Functor.whiskerLeft_app, toTensorSecond_app, NatTrans.comp_app, Iso.symm_hom,
    Functor.associator_inv_app, Iso.refl_inv, Category.id_comp,
    Category.comp_id, comparisonSecond_hom_app, ← comparisonRight_eq_comparison]
  exact toTensor_eq_comparisonRight F hres K L.2

/-- The canonical map at a K-flat `L`, restricted to the left K-flat complexes, commutes with the
shift: it is the K-flat comparison `comparisonFirst`, up to an associator. -/
theorem toTensorFirst_whiskerLeft_commShift (L : CochainComplex B ℤ) (hL : KFlat F L) :
    NatTrans.CommShift
      (Functor.whiskerLeft (kFlatComplexesLeft F).ι (toTensorFirst F hres L)) ℤ := by
  have := comparisonFirst_commShift F L hL
  refine NatTrans.commShift_of_eq_conj (Functor.associator _ _ _).symm (Iso.refl _)
    (comparisonFirst F L hL).hom ?_
  ext K
  simp only [Functor.whiskerLeft_app, toTensorFirst_app, NatTrans.comp_app, Iso.symm_hom,
    Functor.associator_inv_app, Iso.refl_inv, Category.id_comp,
    Category.comp_id, comparisonFirst_hom_app, ← comparisonRight_eq_comparison]
  exact toTensor_eq_comparisonRight F hres K.1 hL

/-- The canonical map at a left K-flat `K` commutes with the shift in the second variable: the
compatibility on K-flat complexes spreads to all complexes along their K-flat resolutions, whose
augmentations the derived bifunctor inverts
(`CategoryTheory.NatTrans.commShift_of_whiskerLeft_of_resolution`). -/
theorem toTensorSecond_commShift_of_kFlatLeft (K : CochainComplex A ℤ) (hK : KFlatLeft F K) :
    NatTrans.CommShift (toTensorSecond F hres K) ℤ :=
  NatTrans.commShift_of_whiskerLeft_of_resolution (kFlatComplexes F).ι _ (fun a L ↦ by
      obtain ⟨P, σ, hP, hσ⟩ := hres L
      have := isIso_derivedBifunctor_map_Q_map F K σ hσ
      have : IsIso ((DerivedCategory.Q ⋙ (derivedBifunctor F).obj
          (DerivedCategory.Q.obj K)).map σ) := by dsimp; infer_instance
      exact ⟨⟨P, hP⟩, σ, NatTrans.isIso_map_shiftFunctor_map σ a⟩)
    (toTensorSecond_whiskerLeft_commShift F hres K hK)

variable (hresLeft : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
    KFlatLeft F P ∧ QuasiIso f)

include hresLeft in
/-- The canonical map at a K-flat `L` commutes with the shift in the first variable: the
compatibility on left K-flat complexes spreads to all complexes along their left K-flat
resolutions. -/
theorem toTensorFirst_commShift_of_kFlat (L : CochainComplex B ℤ) (hL : KFlat F L) :
    NatTrans.CommShift (toTensorFirst F hres L) ℤ :=
  NatTrans.commShift_of_whiskerLeft_of_resolution (kFlatComplexesLeft F).ι _ (fun a K ↦ by
      obtain ⟨P, ρ, hP, hρ⟩ := hresLeft K
      have : IsIso (DerivedCategory.Q.map ρ) :=
        (DerivedCategory.isIso_Q_map_iff_quasiIso _ ρ).2 hρ
      have : IsIso ((DerivedCategory.Q ⋙ (derivedBifunctor F).flip.obj
          (DerivedCategory.Q.obj L)).map ρ) := by dsimp; infer_instance
      exact ⟨⟨P, hP⟩, ρ, NatTrans.isIso_map_shiftFunctor_map ρ a⟩)
    (toTensorFirst_whiskerLeft_commShift F hres L hL)

include hresLeft in
/-- The canonical map `F^L(QK, QL) ⟶ Q(Tot(F(K, L)))` commutes with the shift in the second
variable: for every complex `K`, the square `F^L(QK, Q(L[n])) ≅ F^L(QK, QL)[n] ⟶ Q(Tot(F(K, L)))[n]`
versus `F^L(QK, Q(L[n])) ⟶ Q(Tot(F(K, L[n]))) ≅ Q(Tot(F(K, L)))[n]` commutes, with the shift
structures of the derived bifunctor and of Mathlib's total complex. -/
theorem toTensorSecond_commShift (K : CochainComplex A ℤ) :
    NatTrans.CommShift (toTensorSecond F hres K) ℤ := by
  obtain ⟨K', ρ, hK', hρ⟩ := hresLeft K
  have : IsIso (DerivedCategory.Q.map ρ) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ ρ).2 hρ
  have := toTensorSecond_commShift_of_kFlatLeft F hres K' hK'
  let βS := Functor.whiskerLeft DerivedCategory.Q
    ((derivedBifunctor F).map (DerivedCategory.Q.map ρ))
  let βT := Functor.whiskerRight ((totalBifunctor F).map ρ) (DerivedCategory.Q (C := D))
  have : IsIso βS := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro L
    dsimp [βS]
    infer_instance
  have heq : toTensorSecond F hres K = (asIso βS).inv ≫ toTensorSecond F hres K' ≫ βT := by
    rw [Iso.eq_inv_comp]
    ext L
    have h := toTensor_naturality' F hres ρ (𝟙 L)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
    simpa [βS, βT, toTensorSecond] using h
  rw [heq]
  have : NatTrans.CommShift (asIso βS).hom ℤ := inferInstanceAs (NatTrans.CommShift βS ℤ)
  infer_instance

include hresLeft in
/-- The canonical map of [stacks 06YU] commutes with the shift in the first variable, for every
complex `L`. -/
theorem toTensorFirst_commShift (L : CochainComplex B ℤ) :
    NatTrans.CommShift (toTensorFirst F hres L) ℤ := by
  obtain ⟨L', σ, hL', hσ⟩ := hres L
  have : IsIso (DerivedCategory.Q.map σ) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ σ).2 hσ
  have := toTensorFirst_commShift_of_kFlat F hres hresLeft L' hL'
  let βS := Functor.whiskerLeft DerivedCategory.Q
    ((derivedBifunctor F).flip.map (DerivedCategory.Q.map σ))
  let βT := Functor.whiskerRight ((totalBifunctor F).flip.map σ) (DerivedCategory.Q (C := D))
  have : IsIso βS := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro K
    dsimp [βS]
    infer_instance
  have heq : toTensorFirst F hres L = (asIso βS).inv ≫ toTensorFirst F hres L' ≫ βT := by
    rw [Iso.eq_inv_comp]
    ext K
    have h := toTensor_naturality' F hres (𝟙 K) σ
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    simpa [βS, βT, toTensorFirst] using h
  rw [heq]
  have : NatTrans.CommShift (asIso βS).hom ℤ := inferInstanceAs (NatTrans.CommShift βS ℤ)
  infer_instance

end CochainComplex.KFlatBifunctor

end
