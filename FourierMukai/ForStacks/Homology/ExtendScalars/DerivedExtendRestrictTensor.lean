/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Homology.ExtendScalars.DerivedRestrictTensorAssocShift
public import FourierMukai.ForStacks.Homology.ExtendScalars.RestrictTensorChange
public import FourierMukai.ForStacks.Homology.KFlat.NatTransCommShift

/-!
# Associativity of the derived tensor product with an extension of scalars

Let `f : A → B`, `a : A → C`, `g : C → D` and `b : B → D` form a pushout square of commutative rings
with `a` flat, and let `j : R → C` be a homomorphism.  If `C = A ⊗[k] R` and `D = B ⊗[k] R`, an
object `Y` of `D(C)` is a complex of `(A, R)`-bimodules and its derived extension of scalars along
`g` is the complex `B ⊗ᴸ_A Y` of `(B, R)`-bimodules.  This file constructs the isomorphism
`B ⊗ᴸ_A (Y ⊗ᴸ_R M) ≅ (B ⊗ᴸ_A Y) ⊗ᴸ_R M` of `D(B)`, natural in `Y`, for a K-flat complex `M` of
`R`-modules.  On complexes it is the isomorphism `b ⊗ (y ⊗ m) ↦ (b ⊗ y) ⊗ m`, and it is determined
by its value on K-flat complexes `Y`.

## Main definitions

* `CochainComplex.ExtendScalars.derivedExtendRestrictTensorIso`: the associativity isomorphism.

## Main results

* `CochainComplex.ExtendScalars.derivedExtendRestrictTensorIso_comparison`: its value on K-flat
  complexes.
* `CochainComplex.ExtendScalars.instCommShiftDerivedExtendRestrictTensorIsoHom`: it commutes with
  the shifts of `Y`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
  CochainComplex.KFlatBifunctor

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- The functor from K-flat complexes of `R`-modules to `D(R)`: AxiomMath's
`CochainComplex.KFlatBifunctor.kFlatComplexQ` for the tensor product of modules. -/
local notation "Qᶠ" R:arg => KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat R))

variable {A B C D R : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing R]
  {f : A →+* B} {a : A →+* C} {g : C →+* D} {b : B →+* D} {j : R →+* C} {i : R →+* D}
  (hsq : IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom f) (CommRingCat.ofHom g)
    (CommRingCat.ofHom b)) (h : g.comp j = i)

/-- The isomorphism `B ⊗_A (Y ⊗_R M) ≅ (B ⊗_A Y) ⊗_R M` of complexes of `B`-modules, natural in the
complex `Y`. -/
def extendRestrictTensorNatIso (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    restrictTensorFunctor a j M ⋙ mapCochainComplex f ≅
      mapCochainComplex g ⋙ restrictTensorFunctor b i M :=
  NatIso.ofComponents (fun Y ↦ extendRestrictTensorIso hsq h Y M) fun y ↦
    extendRestrictTensorIso_hom_naturality hsq h y M

variable (f a j) in
/-- The canonical morphism from `B ⊗ᴸ_A (Y ⊗ᴸ_R M)` to the complex `B ⊗_A (Y ⊗_R M)`, natural in the
complex `Y`. -/
def derivedExtendRestrictTensorToComplex (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    DerivedCategory.Q ⋙ (derivedRestrictTensor a j).flip.obj (DerivedCategory.Q.obj M) ⋙
        (totalDerivedExtensionScalars.{u, u, u} f).functor ⟶
      (restrictTensorFunctor a j M ⋙ mapCochainComplex f) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (derivedRestrictTensorToComplex a j M) _ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (extendScalarsComparison f) ≫
      (Functor.associator _ _ _).inv

/-- The diagram chase in the proof of `derivedExtendRestrictTensorToComplex_app`. -/
private lemma toComplex_app_diagram {𝒟 : Type*} [Category* 𝒟] {X Y Z : 𝒟}
    (x : X ⟶ Y) (y : Y ⟶ Z) : 𝟙 _ ≫ x ≫ 𝟙 _ ≫ y ≫ 𝟙 _ = x ≫ y := by
  simp only [Category.id_comp, Category.comp_id]

/-- For complexes `M` and `Y`, the canonical morphism from `B ⊗ᴸ_A (Y ⊗ᴸ_R M)` to `B ⊗_A (Y ⊗_R M)`
is the derived extension of scalars of `Y ⊗ᴸ_R M ⟶ Y ⊗_R M`, followed by the canonical morphism from
the derived to the termwise extension of scalars of `Y ⊗_R M`. -/
lemma derivedExtendRestrictTensorToComplex_app (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (Y : CochainComplex (ModuleCat.{u} C) ℤ) :
    (derivedExtendRestrictTensorToComplex f a j M).app Y =
      (totalDerivedExtensionScalars.{u, u, u} f).functor.map
          ((derivedRestrictTensorToComplex a j M).app Y) ≫
        (extendScalarsComparison f).app (restrictTensor a j Y M) :=
  toComplex_app_diagram _ _

/-- For complexes `M` and `Y`, the canonical morphism from `(D ⊗ᴸ_C Y) ⊗ᴸ_R M` to `(D ⊗_C Y) ⊗_R M`
is the morphism induced by `D ⊗ᴸ_C Y ⟶ D ⊗_C Y`, followed by the canonical morphism from the derived
tensor product with `M` to the tensor product of complexes. -/
lemma derivedBimoduleCompToComplex_app (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (Y : CochainComplex (ModuleCat.{u} C) ℤ) :
    (derivedBimoduleCompToComplex b g i M).app Y =
      ((derivedRestrictTensor b i).flip.obj (DerivedCategory.Q.obj M)).map
          ((extendScalarsComparison g).app Y) ≫
        (derivedRestrictTensorToComplex b i M).app ((mapCochainComplex g).obj Y) :=
  toComplex_app_diagram _ _

variable {M : CochainComplex (ModuleCat.{u} R) ℤ} (hM : M.KFlat)

include hM in
/-- For `M` K-flat, the canonical morphism from `Y ⊗ᴸ_R M` to `Y ⊗_R M` is an isomorphism. -/
lemma isIso_derivedRestrictTensorToComplex_app (Y : CochainComplex (ModuleCat.{u} C) ℤ) :
    IsIso ((derivedRestrictTensorToComplex a j M).app Y) := by
  rw [derivedRestrictTensorToComplex_app]
  exact isIso_derivedRestrictTensorComparison_app_app a j Y hM

include hM in
/-- For `a` flat and `M` and `Y` K-flat, the canonical morphism from `B ⊗ᴸ_A (Y ⊗ᴸ_R M)` to
`B ⊗_A (Y ⊗_R M)` is an isomorphism. -/
lemma isIso_derivedExtendRestrictTensorToComplex_app (ha : a.Flat)
    {Y : CochainComplex (ModuleCat.{u} C) ℤ} (hY : Y.KFlat) :
    IsIso ((derivedExtendRestrictTensorToComplex f a j M).app Y) := by
  have h₁ := isIso_derivedRestrictTensorToComplex_app (a := a) (j := j) hM Y
  have h₂ := isIso_extendScalarsComparison_app f _ (kFlat_restrictTensor a j ha hY hM)
  rw [derivedExtendRestrictTensorToComplex_app]
  exact IsIso.comp_isIso' inferInstance h₂

include hM in
/-- For `M` and `Y` K-flat, the canonical morphism from `(B ⊗ᴸ_A Y) ⊗ᴸ_R M` to `(B ⊗_A Y) ⊗_R M` is
an isomorphism. -/
lemma isIso_derivedBimoduleCompToComplex_app {Y : CochainComplex (ModuleCat.{u} C) ℤ}
    (hY : Y.KFlat) : IsIso ((derivedBimoduleCompToComplex b g i M).app Y) := by
  have h₁ := isIso_derivedRestrictTensorToComplex_app (a := b) (j := i) hM
    ((mapCochainComplex g).obj Y)
  have h₂ := isIso_extendScalarsComparison_app g Y hY
  rw [derivedBimoduleCompToComplex_app]
  exact IsIso.comp_isIso

variable (f j) in
include hM in
/-- For `a` flat and `M` K-flat, the canonical morphism `derivedExtendRestrictTensorToComplex` is an
isomorphism of functors on K-flat complexes. -/
lemma isIso_whiskerLeft_derivedExtendRestrictTensorToComplex (ha : a.Flat) :
    IsIso (Functor.whiskerLeft (kFlatComplexes (curriedTensor (ModuleCat.{u} C))).ι
      (derivedExtendRestrictTensorToComplex f a j M)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun Y ↦ isIso_derivedExtendRestrictTensorToComplex_app hM ha Y.property

variable (g b i) in
include hM in
/-- For `M` K-flat, the canonical morphism `derivedBimoduleCompToComplex` is an isomorphism of
functors on K-flat complexes. -/
lemma isIso_whiskerLeft_derivedBimoduleCompToComplex :
    IsIso (Functor.whiskerLeft (kFlatComplexes (curriedTensor (ModuleCat.{u} C))).ι
      (derivedBimoduleCompToComplex b g i M)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun Y ↦ isIso_derivedBimoduleCompToComplex_app hM Y.property

/-- The associativity isomorphism `B ⊗ᴸ_A (Y ⊗ᴸ_R M) ≅ (B ⊗ᴸ_A Y) ⊗ᴸ_R M` for K-flat complexes
`Y`. -/
def derivedExtendRestrictTensorKFlatIso (ha : a.Flat) :
    Qᶠ C ⋙ (derivedRestrictTensor a j).flip.obj (DerivedCategory.Q.obj M) ⋙
        (totalDerivedExtensionScalars.{u, u, u} f).functor ≅
      Qᶠ C ⋙ (totalDerivedExtensionScalars.{u, u, u} g).functor ⋙
        (derivedRestrictTensor b i).flip.obj (DerivedCategory.Q.obj M) :=
  haveI := isIso_whiskerLeft_derivedExtendRestrictTensorToComplex f j hM ha
  haveI := isIso_whiskerLeft_derivedBimoduleCompToComplex g b i hM
  (asIso (Functor.whiskerLeft (kFlatComplexes (curriedTensor (ModuleCat.{u} C))).ι
      (derivedExtendRestrictTensorToComplex f a j M)) :) ≪≫
    Functor.isoWhiskerLeft (kFlatComplexes (curriedTensor (ModuleCat.{u} C))).ι
      (Functor.isoWhiskerRight (extendRestrictTensorNatIso hsq h M) DerivedCategory.Q) ≪≫
    (asIso (Functor.whiskerLeft (kFlatComplexes (curriedTensor (ModuleCat.{u} C))).ι
      (derivedBimoduleCompToComplex b g i M)) :).symm

/-- The diagram chase in the proof of `derivedExtendRestrictTensorIso_comparison`. -/
private lemma derivedExtendRestrictTensorKFlatIso_diagram {𝒟 : Type*} [Category* 𝒟] {X Y Z W : 𝒟}
    (α : X ≅ Y) (φ : Y ≅ Z) (β : W ≅ Z) :
    (α ≪≫ φ ≪≫ β.symm).hom ≫ β.hom = α.hom ≫ φ.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Associativity of the derived tensor product with an extension of scalars.**  For `a` flat and
a K-flat complex `M` of `R`-modules, the isomorphism `B ⊗ᴸ_A (Y ⊗ᴸ_R M) ≅ (B ⊗ᴸ_A Y) ⊗ᴸ_R M` in
`D(B)`, natural in the object `Y` of `D(C)`. -/
def derivedExtendRestrictTensorIso (ha : a.Flat) :
    (derivedRestrictTensor a j).flip.obj (DerivedCategory.Q.obj M) ⋙
        (totalDerivedExtensionScalars.{u, u, u} f).functor ≅
      (totalDerivedExtensionScalars.{u, u, u} g).functor ⋙
        (derivedRestrictTensor b i).flip.obj (DerivedCategory.Q.obj M) :=
  (Localization.fullyFaithfulWhiskeringLeft (Qᶠ C) (kFlatComplexQuasiIso _) _).preimageIso
    (derivedExtendRestrictTensorKFlatIso hsq h hM ha)

/-- On K-flat complexes `Y`, the associativity isomorphism is the one of complexes, under the
canonical morphisms from derived tensor products to tensor products of complexes. -/
theorem derivedExtendRestrictTensorIso_comparison (ha : a.Flat)
    {Y : CochainComplex (ModuleCat.{u} C) ℤ} (hY : Y.KFlat) :
    (derivedExtendRestrictTensorIso hsq h hM ha).hom.app (DerivedCategory.Q.obj Y) ≫
        (derivedBimoduleCompToComplex b g i M).app Y =
      (derivedExtendRestrictTensorToComplex f a j M).app Y ≫
        DerivedCategory.Q.map (extendRestrictTensorIso hsq h Y M).hom := by
  have h₁ : (derivedExtendRestrictTensorIso hsq h hM ha).hom.app (DerivedCategory.Q.obj Y) =
      (derivedExtendRestrictTensorKFlatIso hsq h hM ha).hom.app ⟨Y, hY⟩ :=
    congrArg (fun τ ↦ NatTrans.app τ ⟨Y, hY⟩)
      ((Localization.fullyFaithfulWhiskeringLeft (Qᶠ C) (kFlatComplexQuasiIso _) _).map_preimage
        (derivedExtendRestrictTensorKFlatIso hsq h hM ha).hom)
  have := isIso_whiskerLeft_derivedExtendRestrictTensorToComplex f j hM ha
  have := isIso_whiskerLeft_derivedBimoduleCompToComplex g b i hM
  rw [h₁]
  exact congrArg (fun τ ↦ NatTrans.app τ ⟨Y, hY⟩) (derivedExtendRestrictTensorKFlatIso_diagram
    (asIso (Functor.whiskerLeft (kFlatComplexes (curriedTensor (ModuleCat.{u} C))).ι
      (derivedExtendRestrictTensorToComplex f a j M)) :)
    (Functor.isoWhiskerLeft (kFlatComplexes (curriedTensor (ModuleCat.{u} C))).ι
      (Functor.isoWhiskerRight (extendRestrictTensorNatIso hsq h M) DerivedCategory.Q))
    (asIso (Functor.whiskerLeft (kFlatComplexes (curriedTensor (ModuleCat.{u} C))).ι
      (derivedBimoduleCompToComplex b g i M)) :))

/-! ### Shifts -/

/-- The isomorphism `B ⊗_A (Y ⊗_R M) ≅ (B ⊗_A Y) ⊗_R M` of complexes at `Y⟦s⟧` and at `Y`. -/
private lemma extendRestrictTensorIso_shift (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (Y : CochainComplex (ModuleCat.{u} C) ℤ) (s : ℤ) :
    ((mapCochainComplex f).map (restrictTensorShiftIso a j Y M s).hom ≫
        extendScalarsShift f (restrictTensor a j Y M) s) ≫
        (extendRestrictTensorIso hsq h Y M).hom⟦s⟧' =
      (extendRestrictTensorIso hsq h (Y⟦s⟧) M).hom ≫
        restrictTensorMap b i (extendScalarsShift g Y s) M ≫
          (restrictTensorShiftIso b i ((mapCochainComplex g).obj Y) M s).hom := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.ExtendScalars.hom_ext fun t ↦ ?_
  let u := (((mapCochainComplex f).map (restrictTensorShiftIso a j Y M s).hom ≫
    extendScalarsShift f (restrictTensor a j Y M) s) ≫
      (extendRestrictTensorIso hsq h Y M).hom⟦s⟧').f n
  let v := ((extendRestrictTensorIso hsq h (Y⟦s⟧) M).hom ≫
    restrictTensorMap b i (extendScalarsShift g Y s) M ≫
      (restrictTensorShiftIso b i ((mapCochainComplex g).obj Y) M s).hom).f n
  refine congrArg (fun r ↦ r t) (restrictTensor_addHom_ext
    (r := u.hom.toAddMonoidHom.comp (ModuleCat.ExtendScalars.mk f 1))
    (s := v.hom.toAddMonoidHom.comp (ModuleCat.ExtendScalars.mk f 1)) fun p r hn y m ↦ ?_)
  have e₁ := restrictTensorShiftIso_hom_f_mk a j Y M s p r n hn y m
  have e₂ := extendRestrictTensorIso_hom_f_mk hsq h Y M (p + s) r (n + s) (by lia) y m
  have e₃ := extendRestrictTensorIso_hom_f_mk hsq h (Y⟦s⟧) M p r n hn y m
  have e₄ := restrictTensorMap_f_mk b i (extendScalarsShift g Y s) M p r n hn
    (ModuleCat.ExtendScalars.mk g 1 y) m
  have e₅ := restrictTensorShiftIso_hom_f_mk b i ((mapCochainComplex g).obj Y) M s p r n hn
    ((extendScalarsShift g Y s).f p (ModuleCat.ExtendScalars.mk g 1 y)) m
  have e₆ := ModuleCat.ExtendScalars.map_mk f ((restrictTensorShiftIso a j Y M s).hom.f n) 1
    (restrictTensorMk a j (Y⟦s⟧) M p r n hn y m)
  have l := (e₆.trans (congrArg (ModuleCat.ExtendScalars.mk f 1) e₁))
  have l' := (congrArg ((extendRestrictTensorIso hsq h Y M).hom.f (n + s)) l).trans e₂
  have r' := (congrArg ((restrictTensorShiftIso b i ((mapCochainComplex g).obj Y) M s).hom.f n)
    ((congrArg ((restrictTensorMap b i (extendScalarsShift g Y s) M).f n) e₃).trans e₄)).trans e₅
  exact l'.trans r'.symm

/-- The isomorphism `B ⊗_A (Y ⊗_R M) ≅ (B ⊗_A Y) ⊗_R M` of complexes commutes with the shifts of
`Y`. -/
instance instCommShiftExtendRestrictTensorNatIsoHom (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    NatTrans.CommShift (extendRestrictTensorNatIso hsq h M).hom ℤ where
  shift_comm s := by
    refine NatTrans.ext (funext fun Y ↦ ?_)
    have h₁ : ((restrictTensorFunctor a j M ⋙ mapCochainComplex f).commShiftIso s).hom.app Y =
        (mapCochainComplex f).map (restrictTensorShiftIso a j Y M s).hom ≫
          extendScalarsShift f (restrictTensor a j Y M) s :=
      Functor.commShiftIso_comp_hom_app _ _ _ _
    have h₂ : ((mapCochainComplex g ⋙ restrictTensorFunctor b i M).commShiftIso s).hom.app Y =
        restrictTensorMap b i (extendScalarsShift g Y s) M ≫
          (restrictTensorShiftIso b i ((mapCochainComplex g).obj Y) M s).hom :=
      Functor.commShiftIso_comp_hom_app _ _ _ _
    exact (congrArg (· ≫ _) h₁).trans ((extendRestrictTensorIso_shift hsq h M Y s).trans
      (congrArg (_ ≫ ·) h₂.symm))

/-- The morphism `derivedExtendRestrictTensorToComplex` commutes with the shifts. -/
instance instCommShiftDerivedExtendRestrictTensorToComplex
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    NatTrans.CommShift (derivedExtendRestrictTensorToComplex f a j M) ℤ := by
  dsimp only [derivedExtendRestrictTensorToComplex]
  infer_instance

/-- The associativity isomorphism `B ⊗ᴸ_A (Y ⊗ᴸ_R M) ≅ (B ⊗ᴸ_A Y) ⊗ᴸ_R M` commutes with the shifts
of `Y`. -/
instance instCommShiftDerivedExtendRestrictTensorIsoHom (ha : a.Flat) :
    NatTrans.CommShift (derivedExtendRestrictTensorIso hsq h hM ha).hom ℤ :=
  commShift_of_comp_eq_of_kFlat _ (derivedBimoduleCompToComplex b g i M)
    (derivedExtendRestrictTensorToComplex f a j M ≫
      Functor.whiskerRight (extendRestrictTensorNatIso hsq h M).hom DerivedCategory.Q)
    (fun _ hY ↦ isIso_derivedBimoduleCompToComplex_app hM hY)
    fun _ hY ↦ derivedExtendRestrictTensorIso_comparison hsq h hM ha hY

end CochainComplex.ExtendScalars
