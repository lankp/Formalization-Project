/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.CategoryTheory.Shift.DetectingCommShiftResolution
public import StacksFrontier.Homology.KFlat.BifunctorComparisonOneVariable
public import StacksFrontier.Homology.KFlat.BifunctorOneSidedComparison
public import StacksFrontier.Homology.KFlat.BifunctorToTotalComplex

/-!
# The canonical map to the total complex commutes with the shifts

`CochainComplex.KFlatBifunctor.toTensor` is the canonical map
`F^L(QK, QL) ⟶ Q(Tot(F(K, L)))` of [Stacks, Tag 06YU], from the derived bifunctor
`CochainComplex.KFlatBifunctor.derivedBifunctor F` to the total complex, for arbitrary cochain
complexes `K` and `L`.  Both sides commute with the shifts in each variable: the derived
bifunctor by its structure `CochainComplex.KFlatBifunctor.derivedBifunctor_commShift₂Int`,
descended from the total complex, and the total complex by Mathlib's
`CategoryTheory.Functor.map₂CochainComplex`, with its signs.  This file proves that the
canonical map is compatible with these shifts, in each variable.

## Main definitions

* `CochainComplex.KFlatBifunctor.toTensorSecond`: the canonical map at a fixed first complex
  `K`, as a natural transformation in the second complex.
* `CochainComplex.KFlatBifunctor.toTensorFirst`: the canonical map at a fixed second complex
  `L`, as a natural transformation in the first complex.

## Main results

* `CochainComplex.KFlatBifunctor.toTensorSecond_commShift`: **the canonical map commutes with
  the shift in the second variable**, for every complex `K`.
* `CochainComplex.KFlatBifunctor.toTensorFirst_commShift`: **the canonical map commutes with the
  shift in the first variable**, for every complex `L`.

## Implementation notes

The proof reduces to the K-flat comparison, which is shift-compatible one variable at a time on
(left) K-flat complexes (`CochainComplex.KFlatBifunctor.comparisonSecond_commShift`,
`comparisonFirst_commShift`).  On a left K-flat `K` and a K-flat `L` the canonical map is that
comparison (`toTensor_eq_comparisonRight`, `comparisonRight_eq_comparison`).  The variable that
moves is then freed by `CategoryTheory.NatTrans.commShift_of_whiskerLeft_of_resolution`, with
K-flat resolutions: the derived bifunctor inverts their augmentations.  The fixed variable is
freed by a resolution `ρ` of it: the canonical map at the resolved complex is that at the
resolution conjugated by the descents of `ρ`, which commute with the shifts because the two
bifunctors' shift structures are natural in the other variable.

Both reductions take K-flat resolutions as hypotheses: in the second variable (`hres`, as for
`CochainComplex.KFlatBifunctor.toTensor` itself) and, for the first variable, left K-flat ones
(`hresLeft`).  For the tensor product of sheaves of modules on a ringed site both exist (Stacks
06YS, with the symmetry of the tensor product for the left ones).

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

/-- **The canonical map of [Stacks, Tag 06YU] at a fixed first complex `K`**, as a natural
transformation in the second complex: its component at `L` is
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

/-- **The canonical map of [Stacks, Tag 06YU] at a fixed second complex `L`**, as a natural
transformation in the first complex: its component at `K` is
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
/-- **The canonical map of [Stacks, Tag 06YU] commutes with the shift in the second variable**:
for every complex `K`, the square
`F^L(QK, Q(L[n])) ≅ F^L(QK, QL)[n] ⟶ Q(Tot(F(K, L)))[n]` versus
`F^L(QK, Q(L[n])) ⟶ Q(Tot(F(K, L[n]))) ≅ Q(Tot(F(K, L)))[n]` commutes, with the shift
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
/-- **The canonical map of [Stacks, Tag 06YU] commutes with the shift in the first variable**:
for every complex `L`, the mirror of `toTensorSecond_commShift`. -/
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

end
