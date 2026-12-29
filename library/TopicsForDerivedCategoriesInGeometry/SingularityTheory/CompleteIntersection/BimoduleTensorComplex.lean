/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedTensorTotalComplex
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensorRetract
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BimoduleTensorUnit

/-!
# The tensor product over the right action on complexes

Let `R` be a commutative `k`-algebra, `K` a complex of `R ⊗[k] R`-modules and `M` a K-flat complex
of `R`-modules.  The tensor product `K ⊗ᴸ_R M` over the right action is computed by the complex of
`R`-modules underlying the total tensor product over `R ⊗[k] R` of `K` with the termwise extension
of scalars of `M` along the second inclusion.  The identification is natural in `K`, and for the
diagonal bimodule it is the isomorphism `R ⊗ᴸ_R M ≅ M`.

## Main definitions

* `DCAG.CompleteIntersection.bimoduleTensorComplex`: the complex computing
  `K ⊗ᴸ_R M`.
* `DCAG.CompleteIntersection.bimoduleTensorComplexIso`: the identification.

## Main results

* `DCAG.CompleteIntersection.bimoduleTensorComplexIso_hom_naturality`: naturality
  in `K`.
* `DCAG.CompleteIntersection.bimoduleTensorComplexIso_hom_comp_diagonal`: the value at
  the diagonal bimodule.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
  CochainComplex.ExtendScalars CochainComplex.KFlatBifunctor ModuleCat

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

set_option quotPrecheck false in
/-- The first inclusion `R → R ⊗[k] R`. -/
local notation "ι₁" =>
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := R)).toRingHom

set_option quotPrecheck false in
/-- The second inclusion `R → R ⊗[k] R`. -/
local notation "ι₂" =>
  (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom

/-- The complex of `R`-modules, through the left action, underlying the total tensor product over
`R ⊗[k] R` of a complex `K` of `R ⊗[k] R`-modules with the extension of scalars of a complex `M` of
`R`-modules along the second inclusion. -/
def bimoduleTensorComplex (K : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.ExtendScalars.restrictTensor ι₁ ι₂ K M

/-- The morphism `K ⊗_R M ⟶ K' ⊗_R M` of complexes induced by a morphism `K ⟶ K'`. -/
def bimoduleTensorComplexMap {K K' : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ} (g : K ⟶ K')
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    bimoduleTensorComplex K M ⟶ bimoduleTensorComplex K' M :=
  CochainComplex.ExtendScalars.restrictTensorMap ι₁ ι₂ g M

variable (K : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ)
  {M : CochainComplex (ModuleCat.{u} R) ℤ} (hM : M.KFlat)

/-- For a K-flat complex `M` of `R`-modules, the tensor product `K ⊗ᴸ_R M` over the right action is
computed by the complex `bimoduleTensorComplex K M`. -/
def bimoduleTensorComplexIso :
    ((bimoduleTensor k R).obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj M) ≅
      DerivedCategory.Q.obj (bimoduleTensorComplex K M) :=
  haveI := isIso_extendScalarsComparison_app ι₂ M hM
  (ModuleCat.restrictScalars.{u, u, u} ι₁).mapDerivedCategory.mapIso
      (((canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj (DerivedCategory.Q.obj K)).mapIso
          (asIso ((extendScalarsComparison ι₂).app M)) ≪≫
        derivedTensorIsoTotalComplex K _ (kFlat_baseChange ι₂ M hM)) ≪≫
    (ModuleCat.restrictScalars.{u, u, u} ι₁).mapDerivedCategoryFactors.app _

variable {K}

/-- The diagram chase in the proof of `bimoduleTensorComplexIso_hom_naturality`. -/
private lemma bimoduleTensorComplexIso_diagram {𝒟 : Type*} [Category* 𝒟] {A B A' B' C C' : 𝒟}
    (m : A ⟶ A') (e : A ⟶ B) (e' : A' ⟶ B') (m' : B ⟶ B') (t : B ⟶ C) (t' : B' ⟶ C') (n : C ⟶ C')
    (w₁ : e ≫ m' = m ≫ e') (w₂ : m' ≫ t' = t ≫ n) : m ≫ e' ≫ t' = (e ≫ t) ≫ n := by
  rw [← reassoc_of% w₁, w₂, Category.assoc]

/-- The diagram chase in the proof of `bimoduleTensorComplexIso_hom_naturality`. -/
private lemma bimoduleTensorComplexIso_diagram2 {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]
    {D : 𝒞 ⥤ 𝒟} {A A' C C' : 𝒞} {E E' : 𝒟} (m : A ⟶ A') (s : A ⟶ C) (s' : A' ⟶ C') (n : C ⟶ C')
    (f : D.obj C ⟶ E) (f' : D.obj C' ⟶ E') (r : E ⟶ E') (w₁ : m ≫ s' = s ≫ n)
    (w₂ : D.map n ≫ f' = f ≫ r) : D.map m ≫ D.map s' ≫ f' = (D.map s ≫ f) ≫ r := by
  rw [← Functor.map_comp_assoc, w₁, Functor.map_comp, Category.assoc, w₂, Category.assoc]

/-- The identification of `K ⊗ᴸ_R M` with a complex is natural in `K`. -/
lemma bimoduleTensorComplexIso_hom_naturality
    {K' : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ} (g : K ⟶ K') :
    ((bimoduleTensor k R).map (DerivedCategory.Q.map g)).app (DerivedCategory.Q.obj M) ≫
        (bimoduleTensorComplexIso K' hM).hom =
      (bimoduleTensorComplexIso K hM).hom ≫
        DerivedCategory.Q.map (bimoduleTensorComplexMap g M) := by
  let T := canonicalDerivedTensorProductFunctor (R ⊗[k] R)
  let D := (ModuleCat.restrictScalars.{u, u, u} ι₁).mapDerivedCategory
  have hE := kFlat_baseChange ι₂ M hM
  have h₁ := (T.map (DerivedCategory.Q.map g)).naturality ((extendScalarsComparison ι₂).app M)
  have h₂ := derivedTensorIsoTotalComplex_hom_naturality g _ hE
  have h₃ := (ModuleCat.restrictScalars.{u, u, u} ι₁).mapDerivedCategoryFactors.hom.naturality
    (((totalBifunctor (curriedTensor (ModuleCat.{u} (R ⊗[k] R)))).map g).app
      (((ModuleCat.extendScalars.{u, u, u} ι₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj M))
  have h₄ := bimoduleTensorComplexIso_diagram _ _ _ _ _ _ _ h₁ h₂
  exact bimoduleTensorComplexIso_diagram2 _ _ _ _ _ _ _ h₄ h₃

/-! ### The diagonal bimodule -/

variable (k) in
/-- For the diagonal bimodule, the complex computing `R ⊗ᴸ_R M` is `M`. -/
def bimoduleTensorComplexDiagonalIso (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    bimoduleTensorComplex (diagonalComplex k R) M ≅ M :=
  restrictTensorRetractIso (lmul'_comp_includeRight k R) (lmul'_comp_includeLeft k R) M

/-- The diagram chase in the proof of `bimoduleTensorComplexIso_hom_comp_diagonal`. -/
private lemma bimoduleTensorComplexIso_diagonal_diagram {𝒟 : Type*} [Category* 𝒟] {A B E F G : 𝒟}
    (x : A ⟶ B) (y : B ⟶ E) (z : E ⟶ F) (w : F ⟶ G) :
    (𝟙 _ ≫ x ≫ 𝟙 _) ≫ (𝟙 _ ≫ y ≫ 𝟙 _ ≫ z ≫ 𝟙 _) ≫ 𝟙 _ ≫ w ≫ 𝟙 _ = x ≫ (y ≫ z) ≫ w := by
  simp only [Category.id_comp, Category.comp_id]

/-- The diagram chase in the proof of `bimoduleTensorComplexIso_hom_comp_diagonal`. -/
private lemma bimoduleTensorComplexIso_diagonal_diagram2 {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]
    {D : 𝒞 ⥤ 𝒟} {X Y Z Z' : 𝒞} {E E' W : 𝒟} (c : X ⟶ Y) (t : Y ⟶ Z) (d : Z ⟶ Z') (f : D.obj Z ⟶ E)
    (f' : D.obj Z' ⟶ E') (e : E ⟶ E') (r : E' ⟶ W) (w : D.map d ≫ f' = f ≫ e) :
    (D.map (c ≫ t) ≫ f) ≫ e ≫ r = D.map c ≫ (D.map (t ≫ d) ≫ f') ≫ r := by
  simp only [Functor.map_comp, Category.assoc, ← reassoc_of% w]

/-- For the diagonal bimodule, the identification of `R ⊗ᴸ_R M` with a complex is the unit
isomorphism `R ⊗ᴸ_R M ≅ M`. -/
lemma bimoduleTensorComplexIso_hom_comp_diagonal :
    (bimoduleTensorComplexIso (diagonalComplex k R) hM).hom ≫
        DerivedCategory.Q.map (bimoduleTensorComplexDiagonalIso k M).hom =
      (bimoduleTensorDiagonalIso k R).hom.app (DerivedCategory.Q.obj M) := by
  let D := (ModuleCat.restrictScalars.{u, u, u} ι₁).mapDerivedCategory
  let L := ((ModuleCat.extendScalars.{u, u, u} ι₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj M
  have hE : CochainComplex.KFlat L := kFlat_baseChange ι₂ M hM
  have hT : toTensor (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) (OneSided.exists_kFlat_quasiIso _)
      (diagonalComplex k R) L =
        (comparisonRight (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) (diagonalComplex k R) L
          hE).hom :=
    toTensor_eq_comparisonRight (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) _ _ hE
  have h₃ := (ModuleCat.restrictScalars.{u, u, u} ι₁).mapDerivedCategoryFactors.hom.naturality
    (diagonalComplexTensorIso k R L).hom
  have hI : (tensorDiagonalIso k R).hom.app (DerivedCategory.Q.obj L) =
      ((derivedBifunctorCanonicalTensorIso (R ⊗[k] R)).inv.app
        (DerivedCategory.Q.obj (diagonalComplex k R))).app (DerivedCategory.Q.obj L) :=
    (congrArg (· ≫ _) (NatTrans.congr_app
      ((canonicalDerivedTensorProductFunctor (R ⊗[k] R)).map_id _) _)).trans (Category.id_comp _)
  have ht : (tensorDiagonalToTermwise k R).app L =
      (derivedTensorIsoTotalComplex (diagonalComplex k R) L hE).hom ≫
        DerivedCategory.Q.map (diagonalComplexTensorIso k R L).hom :=
    (congrArg₂ (fun a b ↦ a ≫ b ≫ _) hI hT).trans (Category.assoc _ _ _).symm
  have hc : (tensorDiagonalComparison k R).app M =
      D.map (((canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj (diagonal k R)).map
        ((extendScalarsComparison ι₂).app M)) ≫
      (D.map ((tensorDiagonalToTermwise k R).app L) ≫
        (ModuleCat.restrictScalars.{u, u, u} ι₁).mapDerivedCategoryFactors.hom.app _) ≫
      DerivedCategory.Q.map ((restrictTensorDiagonalExtendComplexIso k R).hom.app M) := by
    exact bimoduleTensorComplexIso_diagonal_diagram _ _ _ _
  rw [bimoduleTensorDiagonalIso_hom_app_Q, hc, ht]
  exact (congrArg (_ ≫ ·) (DerivedCategory.Q.map_comp _ _)).trans
    (bimoduleTensorComplexIso_diagonal_diagram2 _ _ _ _ _ _ _ h₃)

/-- The isomorphism `R ⊗_R M ≅ M` sends `1 ⊗ m` to `m`. -/
lemma bimoduleTensorComplexDiagonalIso_hom_f_mk (M : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
    (m : M.X n) :
    (bimoduleTensorComplexDiagonalIso k M).hom.f n (restrictTensorMk ι₁ ι₂ (diagonalComplex k R) M
      0 n n (zero_add n) (singleMk ((diagonalModuleEquiv k R).symm 1)) m) = m :=
  restrictTensorRetractIso_hom_f_mk (lmul'_comp_includeRight k R) (lmul'_comp_includeLeft k R) M n m

end DCAG.CompleteIntersection
