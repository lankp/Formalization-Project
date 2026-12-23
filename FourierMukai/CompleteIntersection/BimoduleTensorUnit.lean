/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.DiagonalBimodule
import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.ChangeOfRings
import FourierMukai.ForStacks.Homology.Tor.DerivedTensorLinear
import StacksFrontier.Homology.KFlat.BaseChange
import StacksFrontier.Homology.KFlat.BifunctorToTensorCommShift
import StacksFrontier.Homology.TensorComplex.SingleTensor

/-!
# The diagonal bimodule is a unit for the tensor product over the right action

For a commutative ring `k` and a commutative `k`-algebra `R`, this file constructs the natural
isomorphism `R ⊗ᴸ_R M ≅ M` of [Lan26l, Notation 4.1], where `R` is the diagonal bimodule and
`- ⊗ᴸ_R -` is `FourierMukai.CompleteIntersection.bimoduleTensor`.

## Main definitions

* `FourierMukai.CompleteIntersection.bimoduleTensorDiagonalIso`: the isomorphism of functors
  `(bimoduleTensor k R).obj (diagonal k R) ≅ 𝟭 (D(R))`.

## Main results

* `FourierMukai.CompleteIntersection.bimoduleTensorDiagonalIso_hom_app_Q`: its value on a
  complex.
* `FourierMukai.CompleteIntersection.instCommShiftBimoduleTensorDiagonalIsoHom`: it commutes
  with the shifts.

## Implementation notes

For a complex `M` of `R`-modules there is a canonical morphism `R ⊗ᴸ_R M ⟶ M` in `D(R)`, natural
in the complex and compatible with the shifts
(`FourierMukai.CompleteIntersection.tensorDiagonalComparison`): the composite of the comparison
of derived with termwise extension of scalars along the second inclusion `ι₂` (AxiomMath, Stacks
06Y5); the canonical morphism from the derived tensor product to the total tensor complex
(AxiomMath, `CochainComplex.KFlatBifunctor.toTensorSecond`, Stacks 06YU); the identification of
the total tensor complex of `R[0]` and `L` with the termwise tensor product (AxiomMath, Stacks
0662); and the isomorphism of `R`-modules `R ⊗_{R ⊗[k] R} ((R ⊗[k] R) ⊗_R N) ≅ N`.  It is an
isomorphism when `M` is K-flat, and it descends to a morphism of functors on `D(R)`, which is an
isomorphism because every complex has a K-flat resolution (Stacks 06Y4).

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Notation 4.1.
-/

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace FourierMukai.CompleteIntersection

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
  CochainComplex.KFlatBifunctor

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

-- the multiplication `R ⊗[k] R → R`
set_option quotPrecheck false in
local notation "μ" => (Algebra.TensorProduct.lmul' k (S := R)).toRingHom

-- the first inclusion `R → R ⊗[k] R`
set_option quotPrecheck false in
local notation "ι₁" =>
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := R)).toRingHom

-- the second inclusion `R → R ⊗[k] R`
set_option quotPrecheck false in
local notation "ι₂" => (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom

/-! ### Modules -/

/-- Tensoring an `R ⊗[k] R`-module with the diagonal bimodule is extending its scalars along the
multiplication `R ⊗[k] R → R` and restricting them back. -/
def tensorLeftDiagonalModuleIso :
    tensorLeft (diagonalModule k R) ≅ ModuleCat.extendScalars μ ⋙ ModuleCat.restrictScalars μ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm

lemma lmul'_comp_includeRight : (μ).comp ι₂ = RingHom.id R := by
  ext
  simp

lemma lmul'_comp_includeLeft : (μ).comp ι₁ = RingHom.id R := by
  ext
  simp

/-- For an `R`-module `N`, the `R`-module `R ⊗_{R ⊗[k] R} ((R ⊗[k] R) ⊗_R N)`, where `R ⊗[k] R`
is an `R`-algebra through the second inclusion in the inner tensor product and through the first
in the outer one, is `N`. -/
def restrictTensorDiagonalExtendIso :
    ModuleCat.extendScalars ι₂ ⋙ tensorLeft (diagonalModule k R) ⋙ ModuleCat.restrictScalars ι₁ ≅
      𝟭 (ModuleCat.{u} R) :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (tensorLeftDiagonalModuleIso k R) _) ≪≫
    Functor.isoWhiskerLeft (ModuleCat.extendScalars ι₂) (Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((ModuleCat.extendScalarsComp _ _).symm ≪≫
      eqToIso (congrArg ModuleCat.extendScalars (lmul'_comp_includeRight k R)) ≪≫
      ModuleCat.extendScalarsId R) _ ≪≫ Functor.leftUnitor _ ≪≫
    (ModuleCat.restrictScalarsComp' _ _ _ (lmul'_comp_includeLeft k R).symm).symm ≪≫
    ModuleCat.restrictScalarsId' _ rfl

/-! ### Complexes -/

/-- The comparison of derived with termwise extension of scalars, as a morphism to the composite
of the termwise extension of scalars and the localization functor. -/
def extendScalarsComparison {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    DerivedCategory.Q ⋙ (totalDerivedExtensionScalars.{u, u, u} f).functor ⟶
      (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  (totalDerivedExtensionScalars.{u, u, u} f).comparison

instance {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    NatTrans.CommShift (extendScalarsComparison f) ℤ where
  shift_comm n := by
    ext X
    have h := NatTrans.shift_app_comm (totalDerivedExtensionScalars.{u, u, u} f).comparison n X
    rw [extensionOfScalarsComplexGeneral_commShiftIso_hom_app, Functor.commShiftIso_comp_hom_app,
      Category.assoc] at h
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app, Category.assoc]
    exact h

lemma isIso_extendScalarsComparison_app {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (M : CochainComplex (ModuleCat.{u} A) ℤ) (hM : M.KFlat) :
    IsIso ((extendScalarsComparison f).app M) :=
  (totalDerivedExtensionScalars.{u, u, u} f).comparison_isIso_of_kFlat M hM

/-- The diagonal bimodule as a complex in degree `0`. -/
def diagonalComplex : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ :=
  (CochainComplex.singleFunctor _ 0).obj (diagonalModule k R)

/-- The derived tensor product with the diagonal bimodule is the derived functor of the tensor
product of complexes at the complex `R[0]`. -/
def tensorDiagonalIso :
    (canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj (diagonal k R) ≅
      (derivedBifunctor (curriedTensor (ModuleCat.{u} (R ⊗[k] R)))).obj
        (DerivedCategory.Q.obj (diagonalComplex k R)) :=
  (canonicalDerivedTensorProductFunctor (R ⊗[k] R)).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (diagonalModule k R)) ≪≫
    (derivedBifunctorCanonicalTensorIso (R ⊗[k] R)).symm.app _

instance (K : DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) :
    NatTrans.CommShift ((derivedBifunctorCanonicalTensorIso (R ⊗[k] R)).app K).hom ℤ := by
  have h := canonicalDerivedTensorProduct_commShift_right (R ⊗[k] R) K
  have := Functor.CommShift.ofIso_compatibility
    ((derivedBifunctorCanonicalTensorIso (R ⊗[k] R)).app K) ℤ
  rw [← h] at this
  exact this

instance (K : DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) :
    NatTrans.CommShift ((derivedBifunctorCanonicalTensorIso (R ⊗[k] R)).inv.app K) ℤ :=
  NatTrans.CommShift.of_iso_inv ((derivedBifunctorCanonicalTensorIso (R ⊗[k] R)).app K) ℤ

instance : NatTrans.CommShift (tensorDiagonalIso k R).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    ((canonicalDerivedTensorProductFunctor (R ⊗[k] R)).map
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app (diagonalModule k R)) ≫
    (derivedBifunctorCanonicalTensorIso (R ⊗[k] R)).inv.app _) ℤ)

/-- The total tensor complex of `R[0]` and a complex `L` of `R ⊗[k] R`-modules is the termwise
tensor product of `L` with the diagonal bimodule. -/
def diagonalComplexTensorIso (L : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ) :
    totalComplex (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) (diagonalComplex k R) L ≅
      ((tensorLeft (diagonalModule k R)).mapHomologicalComplex (ComplexShape.up ℤ)).obj L :=
  TotalTensorComplex.SingleTensor.singleTensorIso (diagonalModule k R) L

lemma diagonalComplexTensorIso_inv_f (L : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ) (i : ℤ) :
    (diagonalComplexTensorIso k R L).inv.f i =
      CochainComplex.ιMapBifunctor (diagonalComplex k R) L
        (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) 0 i i (zero_add i) :=
  TotalTensorComplex.SingleTensor.singleTensorTermIso_inv (diagonalModule k R) L i

lemma diagonalComplexTensorIso_hom_naturality
    {L L' : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ} (g : L ⟶ L') :
    ((totalBifunctor (curriedTensor (ModuleCat.{u} (R ⊗[k] R)))).obj (diagonalComplex k R)).map
        g ≫ (diagonalComplexTensorIso k R L').hom =
      (diagonalComplexTensorIso k R L).hom ≫
        ((tensorLeft (diagonalModule k R)).mapHomologicalComplex (ComplexShape.up ℤ)).map g := by
  rw [← cancel_epi (diagonalComplexTensorIso k R L).inv, Iso.inv_hom_id_assoc, ← Category.assoc,
    ← cancel_mono (diagonalComplexTensorIso k R L').inv, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]
  exact TotalTensorComplex.SingleTensor.singleTensorIso_naturality (diagonalModule k R) g

/-- The total tensor complex with `R[0]` is the termwise tensor product with the diagonal
bimodule, as functors on complexes of `R ⊗[k] R`-modules. -/
def diagonalComplexTensorNatIso :
    (totalBifunctor (curriedTensor (ModuleCat.{u} (R ⊗[k] R)))).obj (diagonalComplex k R) ≅
      (tensorLeft (diagonalModule k R)).mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.ofComponents (diagonalComplexTensorIso k R)
    fun g ↦ diagonalComplexTensorIso_hom_naturality k R g

instance : NatTrans.CommShift (diagonalComplexTensorNatIso k R).inv ℤ where
  shift_comm n := by
    refine NatTrans.ext (funext fun L ↦ HomologicalComplex.hom_ext _ _ fun i ↦ ?_)
    simp only [diagonalComplexTensorNatIso, NatIso.ofComponents_inv_app, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, HomologicalComplex.comp_f,
      diagonalComplexTensorIso_inv_f, CochainComplex.shiftFunctor_map_f',
      Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
    refine Eq.trans ?_ (CochainComplex.ι_mapBifunctorShift₂Iso_hom_f (diagonalComplex k R) L
      (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) n 0 i i (zero_add i) (i + n) (i + n) rfl rfl).symm
    simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq, zero_mul,
      Int.negOnePow_zero, one_smul, eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.comp_id]
    exact (Category.id_comp _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _).symm))

instance : NatTrans.CommShift (diagonalComplexTensorNatIso k R).hom ℤ :=
  haveI : NatTrans.CommShift (diagonalComplexTensorNatIso k R).symm.hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (diagonalComplexTensorNatIso k R).inv ℤ)
  NatTrans.CommShift.of_iso_inv (diagonalComplexTensorNatIso k R).symm ℤ

/-- The canonical morphism from the derived tensor product of the diagonal bimodule and a
complex `L` of `R ⊗[k] R`-modules to their termwise tensor product. -/
def tensorDiagonalToTermwise :
    DerivedCategory.Q ⋙ (canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj (diagonal k R) ⟶
      (tensorLeft (diagonalModule k R)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q :=
  Functor.whiskerLeft _ (tensorDiagonalIso k R).hom ≫
    toTensorSecond (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) (OneSided.exists_kFlat_quasiIso _)
      (diagonalComplex k R) ≫
    Functor.whiskerRight (diagonalComplexTensorNatIso k R).hom _

instance : NatTrans.CommShift (tensorDiagonalToTermwise k R) ℤ := by
  have := toTensorSecond_commShift (curriedTensor (ModuleCat.{u} (R ⊗[k] R)))
    (OneSided.exists_kFlat_quasiIso _) (OneSided.exists_kFlatLeft_quasiIso _) (diagonalComplex k R)
  dsimp only [tensorDiagonalToTermwise]
  infer_instance

lemma isIso_tensorDiagonalToTermwise_app (L : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ)
    (hL : L.KFlat) : IsIso ((tensorDiagonalToTermwise k R).app L) := by
  have h : toTensor (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) (OneSided.exists_kFlat_quasiIso _)
      (diagonalComplex k R) L =
        (comparisonRight (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) (diagonalComplex k R) L
          hL).hom :=
    toTensor_eq_comparisonRight (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) _ _ hL
  simp only [tensorDiagonalToTermwise, NatTrans.comp_app, Functor.whiskerLeft_app,
    toTensorSecond_app, Functor.whiskerRight_app, h]
  infer_instance

/-- For a complex `M` of `R`-modules, the restriction along the first inclusion of the termwise
tensor product of the diagonal bimodule with the termwise extension of scalars of `M` along the
second inclusion is `M`. -/
def restrictTensorDiagonalExtendComplexIso :
    (ModuleCat.extendScalars ι₂).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (tensorLeft (diagonalModule k R)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (ModuleCat.restrictScalars ι₁).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      𝟭 (CochainComplex (ModuleCat.{u} R) ℤ) :=
  Functor.isoWhiskerLeft _ (Functor.mapHomologicalComplexCompIso (Iso.refl _) _) ≪≫
    Functor.mapHomologicalComplexCompIso (restrictTensorDiagonalExtendIso k R) _ ≪≫
    Functor.mapHomologicalComplexIdIso _ _

instance : NatTrans.CommShift (restrictTensorDiagonalExtendComplexIso k R).hom ℤ := by
  dsimp only [restrictTensorDiagonalExtendComplexIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

/-! ### The unit isomorphism -/

/-- The functor `M ↦ R ⊗ᴸ_R M`, written as a composite of three functors. -/
abbrev tensorDiagonal :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (totalDerivedExtensionScalars.{u, u, u} ι₂).functor ⋙
    (canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj (diagonal k R) ⋙
    (ModuleCat.restrictScalars ι₁).mapDerivedCategory

/-- The first step of `tensorDiagonalComparison`: derived extension of scalars is compared with
the termwise one. -/
def tensorDiagonalComparisonExtend :
    DerivedCategory.Q ⋙ tensorDiagonal k R ⟶
      (ModuleCat.extendScalars ι₂).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⋙
        (canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj (diagonal k R) ⋙
        (ModuleCat.restrictScalars ι₁).mapDerivedCategory :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (extendScalarsComparison ι₂) _ ≫
    (Functor.associator _ _ _).hom

instance : NatTrans.CommShift (tensorDiagonalComparisonExtend k R) ℤ := by
  dsimp only [tensorDiagonalComparisonExtend]
  infer_instance

/-- The second step of `tensorDiagonalComparison`: the derived tensor product with the diagonal
bimodule is compared with the termwise one, and restriction of scalars is computed termwise. -/
def tensorDiagonalComparisonTensor :
    DerivedCategory.Q ⋙ (canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj (diagonal k R) ⋙
        (ModuleCat.restrictScalars ι₁).mapDerivedCategory ⟶
      ((tensorLeft (diagonalModule k R)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (ModuleCat.restrictScalars ι₁).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
        DerivedCategory.Q :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (tensorDiagonalToTermwise k R) _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (ModuleCat.restrictScalars ι₁).mapDerivedCategoryFactors.hom ≫
    (Functor.associator _ _ _).inv

instance : NatTrans.CommShift (tensorDiagonalComparisonTensor k R) ℤ := by
  dsimp only [tensorDiagonalComparisonTensor]
  infer_instance

/-- The canonical morphism `R ⊗ᴸ_R M ⟶ M` in `D(R)` for a complex `M` of `R`-modules, natural in
the complex. -/
def tensorDiagonalComparison : DerivedCategory.Q ⋙ tensorDiagonal k R ⟶ DerivedCategory.Q :=
  tensorDiagonalComparisonExtend k R ≫
    Functor.whiskerLeft _ (tensorDiagonalComparisonTensor k R) ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (restrictTensorDiagonalExtendComplexIso k R).hom _ ≫
    (Functor.leftUnitor _).hom

instance : NatTrans.CommShift (tensorDiagonalComparison k R) ℤ := by
  dsimp only [tensorDiagonalComparison]
  infer_instance

lemma isIso_tensorDiagonalComparison_app (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (hM : M.KFlat) : IsIso ((tensorDiagonalComparison k R).app M) := by
  have := isIso_extendScalarsComparison_app ι₂ M hM
  have : IsIso ((tensorDiagonalToTermwise k R).app
      (((ModuleCat.extendScalars ι₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) :=
    isIso_tensorDiagonalToTermwise_app k R _ (kFlat_baseChange ι₂ M hM)
  have h₁ : IsIso ((tensorDiagonalComparisonExtend k R).app M) := by
    dsimp only [tensorDiagonalComparisonExtend, NatTrans.comp_app, Functor.whiskerRight_app]
    infer_instance
  have h₂ : IsIso ((tensorDiagonalComparisonTensor k R).app
      (((ModuleCat.extendScalars ι₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) := by
    dsimp only [tensorDiagonalComparisonTensor, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app]
    infer_instance
  dsimp only [tensorDiagonalComparison, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  infer_instance

/-- The morphism `R ⊗ᴸ_R M ⟶ M`, natural in `M` in `D(R)`. -/
def tensorDiagonalHom : tensorDiagonal k R ⟶ 𝟭 _ :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ tensorDiagonal k R) DerivedCategory.Q (tensorDiagonal k R) (𝟭 _)
    (tensorDiagonalComparison k R)

lemma tensorDiagonalHom_app_Q (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (tensorDiagonalHom k R).app (DerivedCategory.Q.obj M) =
      (tensorDiagonalComparison k R).app M := by
  refine (Localization.liftNatTrans_app DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ tensorDiagonal k R) DerivedCategory.Q (tensorDiagonal k R) (𝟭 _)
    (tensorDiagonalComparison k R) M).trans ?_
  simp only [Functor.comp_obj, Functor.id_obj, Localization.Lifting.compLeft_iso, Iso.refl_hom,
    NatTrans.id_app, Localization.Lifting.id_iso, Functor.rightUnitor_inv_app, Category.id_comp]
  exact Category.comp_id _

instance : NatTrans.CommShift (tensorDiagonalHom k R) ℤ := by
  refine Localization.natTrans_commShift_of_whiskerLeft DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) _ ?_
  have h : Functor.whiskerLeft DerivedCategory.Q (tensorDiagonalHom k R) =
      tensorDiagonalComparison k R ≫ (Functor.rightUnitor _).inv := by
    ext M
    rw [Functor.whiskerLeft_app, tensorDiagonalHom_app_Q, NatTrans.comp_app,
      Functor.rightUnitor_inv_app]
    exact (Category.comp_id _).symm
  rw [h]
  infer_instance

instance : IsIso (tensorDiagonalHom k R) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  obtain ⟨P, p, hP, -, hp, -⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u, u} (DerivedCategory.Q.objPreimage X)
  have : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
  have := isIso_tensorDiagonalComparison_app k R P hP
  rw [← tensorDiagonalHom_app_Q] at this
  exact (NatTrans.isIso_app_iff_of_iso (tensorDiagonalHom k R)
    (asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso X)).mp this

/-- **The diagonal bimodule is a unit**: the isomorphism `R ⊗ᴸ_R M ≅ M`, natural in `M`, of
[Lan26l, Notation 4.1]. -/
def bimoduleTensorDiagonalIso :
    (bimoduleTensor k R).obj (diagonal k R) ≅ 𝟭 (DerivedCategory (ModuleCat.{u} R)) :=
  bimoduleTensorObjIso k R (diagonal k R) ≪≫ asIso (tensorDiagonalHom k R)

lemma bimoduleTensorDiagonalIso_hom_app_Q (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (bimoduleTensorDiagonalIso k R).hom.app (DerivedCategory.Q.obj M) =
      (tensorDiagonalComparison k R).app M := by
  rw [bimoduleTensorDiagonalIso, Iso.trans_hom, NatTrans.comp_app, asIso_hom,
    tensorDiagonalHom_app_Q]
  exact Category.id_comp _

/-- The isomorphism `R ⊗ᴸ_R M ≅ M` commutes with the shifts. -/
instance instCommShiftBimoduleTensorDiagonalIsoHom :
    NatTrans.CommShift (bimoduleTensorDiagonalIso k R).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    ((bimoduleTensorObjIso k R (diagonal k R)).hom ≫ tensorDiagonalHom k R) ℤ)

end FourierMukai.CompleteIntersection
