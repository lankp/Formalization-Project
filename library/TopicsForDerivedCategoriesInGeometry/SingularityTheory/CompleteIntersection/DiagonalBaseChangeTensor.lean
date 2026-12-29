/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedCounitComplex
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.DerivedExtendRestrictTensor
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BarComplexTensor
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BimoduleTensorAssoc
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BimoduleTensorShift

/-!
# The derived self-tensor product of a quotient tensored with a complex

Let `A → R` be a surjection of commutative `k`-algebras, given as an extension
`P : Algebra.Extension k R`, with `A` and `R` projective over `k`.  The ring `R` is an
`(A, R)`-bimodule, and its derived extension of scalars $R \otimes^{\mathbf L}_A R$ along the left
`A`-action is an object of `D(R ⊗[k] R)`.  This file constructs the isomorphisms
$$\mathcal T_{R/A} \otimes^{\mathbf L}_R M \cong
(R \otimes^{\mathbf L}_A R) \otimes^{\mathbf L}_R M \cong
R \otimes^{\mathbf L}_A (R \otimes^{\mathbf L}_R M) \cong R \otimes^{\mathbf L}_A M$$
of `D(R)`, the second being the associativity of the derived tensor product, and it proves that
under their composite the counit $R \otimes^{\mathbf L}_A M \to M$ is induced by the augmentation
$\mathcal T_{R/A} \to R$ ([Lan26l, proof of Lemma 4.5]).

## Main definitions

* `DCAG.CompleteIntersection.derivedSelfTensor`: $R \otimes^{\mathbf L}_A R$ in
  `D(R ⊗[k] R)`.
* `DCAG.CompleteIntersection.diagonalBaseChangeIsoSelfTensor`: the isomorphism
  $\mathcal T_{R/A} \cong R \otimes^{\mathbf L}_A R$.
* `DCAG.CompleteIntersection.selfTensorAssocIso`: the associativity isomorphism.
* `DCAG.CompleteIntersection.extensionBimoduleTensorIso`: the isomorphism
  $R \otimes^{\mathbf L}_R M \cong M$ of `D(A)`.
* `DCAG.CompleteIntersection.diagonalBaseChangeTensorIso`: the composite isomorphism.

## Main results

* `DCAG.CompleteIntersection.exists_iso_diagonalBaseChange_tensor`: the isomorphism
  $\mathcal T_{R/A} \otimes^{\mathbf L}_R M \cong R \otimes^{\mathbf L}_A M$, under which the
  augmentation is the counit.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 4.5.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open CochainComplex.DerivedExtensionScalars CochainComplex.ExtendScalars _root_.ModuleCat
open RingTheory.TorIndependence (totalDerivedExtensionScalarsAdjunction)

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

set_option quotPrecheck false in
/-- The first inclusion `X → X ⊗[k] R`. -/
local notation "inl" X:arg R:arg =>
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := X) (B := R)).toRingHom

set_option quotPrecheck false in
/-- The second inclusion `R → X ⊗[k] R`. -/
local notation "inr" X:arg R:arg =>
  (Algebra.TensorProduct.includeRight (R := k) (A := X) (B := R)).toRingHom

/-- The `(A, R)`-bimodule `R`, in degree `0` of `D(A ⊗[k] R)`. -/
def extensionBimodule : DerivedCategory (ModuleCat.{u} (P.Ring ⊗[k] R)) :=
  DerivedCategory.Q.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
    (extensionModule P))

/-- The derived tensor product $R \otimes^{\mathbf L}_A R$ as an object of `D(R ⊗[k] R)`: the
derived extension of scalars of the `(A, R)`-bimodule `R` along the left `A`-action. -/
def derivedSelfTensor : DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) :=
  (totalDerivedExtensionScalars.{u, u, u} (extensionTensorLeft P)).functor.obj (extensionBimodule P)

section KFlat

variable {M : CochainComplex (ModuleCat.{u} R) ℤ} (hM : M.KFlat)

/-- For a K-flat complex `M` of `R`-modules, the isomorphism $R \otimes^{\mathbf L}_R M \cong M$ of
`D(A)`, where `R` is regarded as an `(A, R)`-bimodule. -/
def extensionBimoduleTensorIso :
    ((algebraTensor k P.Ring R).obj (extensionBimodule P)).obj (DerivedCategory.Q.obj M) ≅
      (restrictScalars.{u, u, u} (algebraMap P.Ring R)).mapDerivedCategory.obj
        (DerivedCategory.Q.obj M) :=
  haveI := isIso_derivedRestrictTensorToComplex_app (a := inl P.Ring R) (j := inr P.Ring R) hM
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (extensionModule P))
  (asIso ((derivedRestrictTensorToComplex (inl P.Ring R) (inr P.Ring R) M).app
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (extensionModule P))) :) ≪≫
    DerivedCategory.Q.mapIso (asIso (extensionModuleTensorHom P M) :) ≪≫
      (restrictScalars.{u, u, u} (algebraMap P.Ring R)).mapDerivedCategoryFactors.symm.app M

variable [Module.Projective k R]

/-- **Associativity.**  For a K-flat complex `M` of `R`-modules, the isomorphism
$(R \otimes^{\mathbf L}_A R) \otimes^{\mathbf L}_R M \cong
R \otimes^{\mathbf L}_A (R \otimes^{\mathbf L}_R M)$ of `D(R)`. -/
def selfTensorAssocIso :
    ((bimoduleTensor k R).obj (derivedSelfTensor P)).obj (DerivedCategory.Q.obj M) ≅
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap P.Ring R)).functor.obj
        (((algebraTensor k P.Ring R).obj (extensionBimodule P)).obj (DerivedCategory.Q.obj M)) :=
  ((derivedExtendRestrictTensorIso
    (CommRingCat.isPushout_includeLeft_map k R (IsScalarTower.toAlgHom k P.Ring R))
    (extensionTensorLeft_comp_includeRight P) hM
      (RingHom.flat_algebraMap_iff.2 inferInstance)).app (extensionBimodule P)).symm

variable [Module.Projective k P.Ring]

/-- The bar resolution of `R` by projective `A ⊗[k] R`-modules, as an isomorphism of
`D(A ⊗[k] R)`. -/
def extensionBarComplexIso :
    DerivedCategory.Q.obj (extensionBarComplex P) ≅ extensionBimodule P :=
  (asIso (DerivedCategory.Q.map (extensionBarComplexAugmentation P)) :)

/-- The isomorphism $\mathcal T_{R/A} \cong R \otimes^{\mathbf L}_A R$ of `D(R ⊗[k] R)`: the bar
resolution of `R` by projective `A ⊗[k] R`-modules, tensored over `A` with `R`, is the bar complex
computing $\mathcal T_{R/A}$. -/
def diagonalBaseChangeIsoSelfTensor : diagonalBaseChange P ≅ derivedSelfTensor P :=
  haveI := isIso_extendScalarsComparison_app (extensionTensorLeft P) _
    (kFlat_extensionBarComplex P)
  diagonalBaseChangeIsoBarComplex P ≪≫
    DerivedCategory.Q.mapIso (extendExtensionBarComplexIso P).symm ≪≫
    (asIso ((extendScalarsComparison (extensionTensorLeft P)).app (extensionBarComplex P))).symm ≪≫
    (totalDerivedExtensionScalars.{u, u, u} (extensionTensorLeft P)).functor.mapIso
      (extensionBarComplexIso P)

/-- For a K-flat complex `M` of `R`-modules, the isomorphism
$\mathcal T_{R/A} \otimes^{\mathbf L}_R M \cong (R \otimes^{\mathbf L}_A R) \otimes^{\mathbf L}_R M
\cong R \otimes^{\mathbf L}_A M$ of `D(R)`, by associativity of the derived tensor product. -/
def diagonalBaseChangeTensorIso :
    ((bimoduleTensor k R).obj (diagonalBaseChange P)).obj (DerivedCategory.Q.obj M) ≅
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap P.Ring R)).functor.obj
        ((restrictScalars.{u, u, u} (algebraMap P.Ring R)).mapDerivedCategory.obj
          (DerivedCategory.Q.obj M)) :=
  ((bimoduleTensor k R).mapIso (diagonalBaseChangeIsoSelfTensor P)).app _ ≪≫
    selfTensorAssocIso P hM ≪≫
    (totalDerivedExtensionScalars.{u, u, u} (algebraMap P.Ring R)).functor.mapIso
      (extensionBimoduleTensorIso P hM)

/-- The diagram chase in the proof of `diagonalBaseChangeTensorIso_hom`. -/
private lemma diagonalBaseChangeTensorIso_hom_diagram {𝒜 ℬ 𝒞 𝒟 : Type*} [Category* 𝒜]
    [Category* ℬ] [Category* 𝒞] [Category* 𝒟] {L : 𝒜 ⥤ 𝒟} {Φ : 𝒞 ⥤ 𝒟} {G : ℬ ⥤ 𝒞} {Ψ : ℬ ⥤ 𝒜}
    (α : Ψ ⋙ L ≅ G ⋙ Φ) {T X B : 𝒞} {y e : ℬ} {X' B' Z : 𝒟} {W E N : 𝒜} (t : T ⟶ B) (u : X ≅ B)
    (c : G.obj y ≅ X) (s : y ⟶ e) (qX : Φ.obj X ⟶ X') (qB : Φ.obj B ⟶ B') (u' : X' ≅ B')
    (py : Ψ.obj y ≅ W) (pe : Ψ.obj e ⟶ E) (s' : W ⟶ E) (τ : E ⟶ N) (cL : L.obj W ≅ Z) (x : Z ≅ X')
    (w₁ : Φ.map u.hom ≫ qB = qX ≫ u'.hom) (w₂ : Ψ.map s ≫ pe = py.hom ≫ s')
    (w₃ : α.hom.app y ≫ Φ.map c.hom ≫ qX = (L.map py.hom ≫ cL.hom) ≫ x.hom) :
    Φ.map (t ≫ u.inv ≫ c.inv ≫ G.map s) ≫ α.inv.app e ≫ L.map (pe ≫ τ) =
      Φ.map t ≫ qB ≫ (u'.inv ≫ x.inv) ≫ cL.inv ≫ L.map (s' ≫ τ) := by
  have h₁ : Φ.map (G.map s) ≫ α.inv.app e = α.inv.app y ≫ L.map (Ψ.map s) := α.inv.naturality s
  have h₂ : Φ.map c.inv ≫ α.inv.app y = qX ≫ x.inv ≫ cL.inv ≫ L.map py.inv := by
    have h : L.map py.hom ≫ L.map py.inv = 𝟙 _ := by rw [← L.map_comp, py.hom_inv_id, L.map_id]
    have h' : Φ.map c.hom ≫ Φ.map c.inv = 𝟙 _ := by rw [← Φ.map_comp, c.hom_inv_id, Φ.map_id]
    rw [Category.assoc] at w₃
    rw [← cancel_epi (Φ.map c.hom), reassoc_of% h', ← cancel_epi (α.hom.app y),
      Iso.hom_inv_id_app, reassoc_of% w₃, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
    exact h.symm
  have h₃ : Φ.map u.inv ≫ qX = qB ≫ u'.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← w₁, ← Φ.map_comp_assoc, u.inv_hom_id, Φ.map_id,
      Category.id_comp]
  simp only [Φ.map_comp, Category.assoc, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃,
    ← L.map_comp, reassoc_of% w₂, Iso.inv_hom_id_assoc]

/-- The isomorphism `diagonalBaseChangeTensorIso` in terms of the canonical morphisms from the
derived functors to the functors on complexes, for the bar resolution of `R` over `A ⊗[k] R`: the
morphism from $\mathcal T_{R/A} \otimes^{\mathbf L}_R M$ to the tensor product of the bar complex
with `M`, the isomorphisms of the latter with `R ⊗_A W`, the inverse of the morphism from the
derived extension of scalars of `W`, and the augmentation `W → M`. -/
private lemma diagonalBaseChangeTensorIso_hom_eq_comparison :
    haveI : IsIso ((extendScalarsComparison (algebraMap P.Ring R)).app (extensionBarTensor P M)) :=
      isIso_extendScalarsComparison_app _ _ (kFlat_extensionBarTensor P hM)
    (diagonalBaseChangeTensorIso P hM).hom =
      ((bimoduleTensor k R).map (diagonalBaseChangeIsoBarComplex P).hom).app
          (DerivedCategory.Q.obj M) ≫
        (derivedRestrictTensorToComplex (inl R R) (inr R R) M).app
            ((mapCochainComplex (extensionTensorMap P)).obj
              (diagonalBarResolution k P.Ring).cochainComplex) ≫
          (DerivedCategory.Q.map
              (restrictTensorMap (inl R R) (inr R R) (extendExtensionBarComplexIso P).inv M) ≫
            DerivedCategory.Q.map (extendRestrictTensorIso
              (CommRingCat.isPushout_includeLeft_map k R (IsScalarTower.toAlgHom k P.Ring R))
              (extensionTensorLeft_comp_includeRight P) (extensionBarComplex P) M).inv) ≫
          (asIso ((extendScalarsComparison (algebraMap P.Ring R)).app
            (extensionBarTensor P M))).inv ≫
            (totalDerivedExtensionScalars.{u, u, u} (algebraMap P.Ring R)).functor.map
              (DerivedCategory.Q.map (restrictTensorMap (inl P.Ring R) (inr P.Ring R)
                  (extensionBarComplexAugmentation P) M) ≫
                DerivedCategory.Q.map (extensionModuleTensorHom P M) ≫
                  (restrictScalars.{u, u, u}
                    (algebraMap P.Ring R)).mapDerivedCategoryFactors.inv.app M) := by
  let hsq := CommRingCat.isPushout_includeLeft_map k R (IsScalarTower.toAlgHom k P.Ring R)
  let h := extensionTensorLeft_comp_includeRight P
  let Y := extensionBarComplex P
  have ha : (inl P.Ring R).Flat := RingHom.flat_algebraMap_iff.2 inferInstance
  have hY : Y.KFlat := kFlat_extensionBarComplex P
  have : IsIso ((extendScalarsComparison (extensionTensorLeft P)).app Y) :=
    isIso_extendScalarsComparison_app (extensionTensorLeft P) Y hY
  have : IsIso ((extendScalarsComparison (algebraMap P.Ring R)).app (extensionBarTensor P M)) :=
    isIso_extendScalarsComparison_app _ _ (kFlat_extensionBarTensor P hM)
  have : IsIso ((derivedRestrictTensorToComplex (inl P.Ring R) (inr P.Ring R) M).app Y) :=
    isIso_derivedRestrictTensorToComplex_app hM Y
  let c := asIso ((extendScalarsComparison (extensionTensorLeft P)).app Y)
  let cL := asIso ((extendScalarsComparison (algebraMap P.Ring R)).app (extensionBarTensor P M))
  let py := asIso ((derivedRestrictTensorToComplex (inl P.Ring R) (inr P.Ring R) M).app Y)
  have w₁ := (derivedRestrictTensorToComplex (inl R R) (inr R R) M).naturality
    (extendExtensionBarComplexIso P).hom
  have w₂ := (derivedRestrictTensorToComplex (inl P.Ring R) (inr P.Ring R) M).naturality
    (extensionBarComplexAugmentation P)
  have w₃ := derivedExtendRestrictTensorIso_comparison hsq h hM ha hY
  rw [derivedExtendRestrictTensorToComplex_app, derivedBimoduleCompToComplex_app] at w₃
  exact diagonalBaseChangeTensorIso_hom_diagram (derivedExtendRestrictTensorIso hsq h hM ha)
    (diagonalBaseChangeIsoBarComplex P).hom
    (DerivedCategory.Q.mapIso (extendExtensionBarComplexIso P)) c
    (DerivedCategory.Q.map (extensionBarComplexAugmentation P))
    ((derivedRestrictTensorToComplex (inl R R) (inr R R) M).app _)
    ((derivedRestrictTensorToComplex (inl R R) (inr R R) M).app _)
    (DerivedCategory.Q.mapIso ((restrictTensorFunctor (inl R R) (inr R R) M).mapIso
      (extendExtensionBarComplexIso P))) py
    ((derivedRestrictTensorToComplex (inl P.Ring R) (inr P.Ring R) M).app _)
    (DerivedCategory.Q.map (restrictTensorMap (inl P.Ring R) (inr P.Ring R)
      (extensionBarComplexAugmentation P) M))
    (DerivedCategory.Q.map (extensionModuleTensorHom P M) ≫ (restrictScalars.{u, u, u}
      (algebraMap P.Ring R)).mapDerivedCategoryFactors.inv.app M) cL
    (DerivedCategory.Q.mapIso (extendRestrictTensorIso hsq h Y M)) w₁ w₂ w₃

/-- On complexes, the isomorphism `diagonalBaseChangeTensorIso` is the isomorphism of
`R ⊗_A W` with the tensor product of the bar complex with `M`, where `W → M` is the bar resolution
of `R` over `A ⊗[k] R` tensored with `M`. -/
lemma diagonalBaseChangeTensorIso_hom :
    haveI := quasiIso_extensionBarTensorAugmentation P hM
    (diagonalBaseChangeTensorIso P hM).hom =
      ((bimoduleTensor k R).map (diagonalBaseChangeIsoBarComplex P).hom).app
          (DerivedCategory.Q.obj M) ≫
        (bimoduleTensorComplexIso _ hM).hom ≫
          DerivedCategory.Q.map (extendExtensionBarTensorIso P M).inv ≫
            (extensionIsoOfKFlat (algebraMap P.Ring R) (kFlat_extensionBarTensor P hM)
              (extensionBarTensorAugmentation P M)).hom := by
  have := quasiIso_extensionBarTensorAugmentation P hM
  have : IsIso ((extendScalarsComparison (algebraMap P.Ring R)).app (extensionBarTensor P M)) :=
    isIso_extendScalarsComparison_app _ _ (kFlat_extensionBarTensor P hM)
  let L := totalDerivedExtensionScalars.{u, u, u} (algebraMap P.Ring R)
  let F := (restrictScalars.{u, u, u} (algebraMap P.Ring R)).mapDerivedCategoryFactors
  have hB := bimoduleTensorToComplex_app (k := k) ((mapCochainComplex (extensionTensorMap P)).obj
    (diagonalBarResolution k P.Ring).cochainComplex) hM
  have hx := DerivedCategory.Q.map_comp
    (restrictTensorMap (inl R R) (inr R R) (extendExtensionBarComplexIso P).inv M)
    (extendRestrictTensorIso
      (CommRingCat.isPushout_includeLeft_map k R (IsScalarTower.toAlgHom k P.Ring R))
      (extensionTensorLeft_comp_includeRight P) (extensionBarComplex P) M).inv
  have hs := (congrArg DerivedCategory.Q.map (extensionBarTensorAugmentation_eq P M)).trans
    (DerivedCategory.Q.map_comp _ _)
  have hs' := (congrArg (· ≫ F.inv.app M) hs).trans (Category.assoc _ _ _)
  refine (diagonalBaseChangeTensorIso_hom_eq_comparison P hM).trans ?_
  refine congrArg (_ ≫ ·) (congrArg₂ (fun u v ↦ u ≫ v) hB
    (congrArg₂ (fun u v ↦ u ≫ v) hx.symm ?_))
  exact congrArg (fun v ↦ (asIso ((extendScalarsComparison (algebraMap P.Ring R)).app
    (extensionBarTensor P M))).inv ≫ L.functor.map v) hs'.symm

/-- The diagram chase in the proof of `diagonalBaseChangeTensorIso_hom_comp_counit`. -/
private lemma diagonalBaseChangeTensorIso_counit_diagram {𝒟 : Type*} [Category* 𝒟]
    {A B C D E F G H : 𝒟} (a : A ⟶ B) (i : B ⟶ C) (t : D ≅ C) (x : D ⟶ E) (c : E ⟶ F) (b : C ⟶ G)
    (d : G ⟶ F) (b' : B ⟶ H) (i' : H ⟶ G) (u : H ⟶ F) (w₁ : x ≫ c = t.hom ≫ b ≫ d)
    (w₂ : b' ≫ i' = i ≫ b) (w₃ : i' ≫ d = u) : (a ≫ i ≫ t.inv ≫ x) ≫ c = (a ≫ b') ≫ u := by
  simp only [Category.assoc, w₁, Iso.inv_hom_id_assoc, ← w₃, reassoc_of% w₂]

/-- Under $\mathcal T_{R/A} \otimes^{\mathbf L}_R M \cong R \otimes^{\mathbf L}_A M$, the counit
$R \otimes^{\mathbf L}_A M \to M$ is induced by the augmentation $\mathcal T_{R/A} \to R$. -/
lemma diagonalBaseChangeTensorIso_hom_comp_counit :
    (diagonalBaseChangeTensorIso P hM).hom ≫
        (totalDerivedExtensionScalarsAdjunction (algebraMap P.Ring R)).counit.app
          (DerivedCategory.Q.obj M) =
      ((bimoduleTensor k R).map (diagonalBaseChangeAugmentation P)).app (DerivedCategory.Q.obj M) ≫
        (bimoduleTensorDiagonalIso k R).hom.app (DerivedCategory.Q.obj M) := by
  have := quasiIso_extensionBarTensorAugmentation P hM
  let Q := DerivedCategory.Q (C := ModuleCat.{u} R)
  let t := extendExtensionBarTensorIso P M
  let b := bimoduleTensorComplexMap (barAugmentationComplex P) M
  let d := (bimoduleTensorComplexDiagonalIso k M).hom
  have h₁ := extensionIsoOfKFlat_hom_comp_counit (algebraMap P.Ring R)
    (kFlat_extensionBarTensor P hM) (extensionBarTensorAugmentation P M)
  rw [homEquiv_symm_extensionBarTensorAugmentation] at h₁
  have h₂ : Q.map (t.hom ≫ b ≫ d) = Q.map t.hom ≫ Q.map b ≫ Q.map d :=
    (Q.map_comp _ _).trans (congrArg (_ ≫ ·) (Q.map_comp _ _))
  have h₃ := bimoduleTensorComplexIso_hom_naturality hM (barAugmentationComplex P)
  have h₄ := bimoduleTensorComplexIso_hom_comp_diagonal (k := k) hM
  have h₅ : ((bimoduleTensor k R).map (diagonalBaseChangeAugmentation P)).app (Q.obj M) =
      ((bimoduleTensor k R).map (diagonalBaseChangeIsoBarComplex P).hom).app (Q.obj M) ≫
        ((bimoduleTensor k R).map (DerivedCategory.Q.map (barAugmentationComplex P))).app
          (Q.obj M) :=
    NatTrans.congr_app (Functor.map_comp _ _ _) _
  rw [diagonalBaseChangeTensorIso_hom]
  exact (diagonalBaseChangeTensorIso_counit_diagram _ _ (Q.mapIso t) _ _ _ _ _ _ _ (h₁.trans h₂)
    h₃ h₄).trans (congrArg (· ≫ _) h₅.symm)

end KFlat

variable [Module.Projective k R] [Module.Projective k P.Ring]

/-- The diagram chase in the proof of `exists_iso_diagonalBaseChange_tensor`. -/
private lemma exists_iso_diagonalBaseChange_tensor_diagram {𝒟 : Type*} [Category* 𝒟]
    {X X' Y Y' Z Z' : 𝒟} (b : X ⟶ X') (e : X' ⟶ Y') (t : Y' ⟶ Y) (c : Y ⟶ Z) (c' : Y' ⟶ Z')
    (j : Z' ≅ Z) (a' : X' ⟶ Z') (a : X ⟶ Z) (w₁ : t ≫ c = c' ≫ j.hom) (w₂ : e ≫ c' = a')
    (w₃ : b ≫ a' = a ≫ j.inv) : (b ≫ e ≫ t) ≫ c = a := by
  simp only [Category.assoc, w₁, reassoc_of% w₂, reassoc_of% w₃, Iso.inv_hom_id,
    Category.comp_id]

/-- For every `M` in `D(R)` there is an isomorphism
$\mathcal T_{R/A} \otimes^{\mathbf L}_R M \cong R \otimes^{\mathbf L}_A M$ of `D(R)`, under
which the morphism to `M` induced by the augmentation $\mathcal T_{R/A} \to R$ is the counit of the
adjunction between derived extension and restriction of scalars. -/
theorem exists_iso_diagonalBaseChange_tensor (M : DerivedCategory (ModuleCat.{u} R)) :
    ∃ e : ((bimoduleTensor k R).obj (diagonalBaseChange P)).obj M ≅
        (totalDerivedExtensionScalars.{u, u, u} (algebraMap P.Ring R)).functor.obj
          ((restrictScalars.{u, u, u} (algebraMap P.Ring R)).mapDerivedCategory.obj M),
      e.hom ≫ (totalDerivedExtensionScalarsAdjunction (algebraMap P.Ring R)).counit.app M =
        ((bimoduleTensor k R).map (diagonalBaseChangeAugmentation P)).app M ≫
          (bimoduleTensorDiagonalIso k R).hom.app M := by
  obtain ⟨K, hK, ⟨i⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative M
  let adj := totalDerivedExtensionScalarsAdjunction (algebraMap P.Ring R)
  let T := (restrictScalars.{u, u, u} (algebraMap P.Ring R)).mapDerivedCategory ⋙
    (totalDerivedExtensionScalars.{u, u, u} (algebraMap P.Ring R)).functor
  let B := (bimoduleTensor k R).obj (diagonalBaseChange P)
  let a := (bimoduleTensor k R).map (diagonalBaseChangeAugmentation P) ≫
    (bimoduleTensorDiagonalIso k R).hom
  let e : B.obj (DerivedCategory.Q.obj K) ≅ T.obj (DerivedCategory.Q.obj K) :=
    diagonalBaseChangeTensorIso P hK
  have he : e.hom ≫ adj.counit.app _ = a.app (DerivedCategory.Q.obj K) :=
    diagonalBaseChangeTensorIso_hom_comp_counit P hK
  refine ⟨B.mapIso i.symm ≪≫ e ≪≫ T.mapIso i, ?_⟩
  have h₁ : T.map i.hom ≫ adj.counit.app M = adj.counit.app _ ≫ i.hom :=
    adj.counit.naturality i.hom
  have h₂ : B.map i.inv ≫ a.app _ = a.app M ≫ i.inv := a.naturality i.inv
  exact exists_iso_diagonalBaseChange_tensor_diagram _ _ _ _ _ i _ _ h₁ he h₂

end DCAG.CompleteIntersection
