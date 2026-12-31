/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.Tor.DerivedTensorBoundedAbove
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensorKFlat
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensorTranspose
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BimoduleTensorComplex
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeAugmentation
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ExtensionBarResolution

/-!
# The bar complex tensored with a complex of modules

Let `A → R` be a surjection of commutative `k`-algebras, given as an extension
`P : Algebra.Extension k R`, with `A` and `R` projective over `k`, and `M` a K-flat complex of
`R`-modules.  The bar resolution of `R` by projective `A ⊗[k] R`-modules, tensored over `R` with
`M`, is a K-flat complex `W` of `A`-modules with a quasi-isomorphism `W ⟶ M`.  The complex
`R ⊗_A W` is the tensor product over the right action of `M` with the bar complex computing
$\mathcal T_{R/A}$, and the morphism `R ⊗_A W ⟶ M` adjoint to `W ⟶ M` is the one induced by the
augmentation of the bar complex.

## Main definitions

* `DCAG.CompleteIntersection.extensionBarTensor`: the complex `W`.
* `DCAG.CompleteIntersection.extensionBarTensorAugmentation`: the morphism `W ⟶ M`.
* `DCAG.CompleteIntersection.extendExtensionBarTensorIso`: `R ⊗_A W` is the tensor
  product of the bar complex with `M`.
* `DCAG.CompleteIntersection.extensionModuleTensorHom`: the isomorphism `R ⊗_R M ≅ M` of
  complexes of `A`-modules.

## Main results

* `DCAG.CompleteIntersection.kFlat_extensionBarTensor`: `W` is K-flat over `A`.
* `DCAG.CompleteIntersection.quasiIso_extensionBarTensorAugmentation`: `W ⟶ M` is a
  quasi-isomorphism.
* `DCAG.CompleteIntersection.homEquiv_symm_extensionBarTensorAugmentation`: the adjoint
  morphism.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3, Lemma 4.5.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open CochainComplex.ExtendScalars ModuleCat

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

set_option quotPrecheck false in
/-- The homomorphism `A → R` of the extension. -/
local notation "φ" => algebraMap P.Ring R

set_option quotPrecheck false in
/-- The first inclusion `A → A ⊗[k] R`. -/
local notation "j₁" =>
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := P.Ring) (B := R)).toRingHom

set_option quotPrecheck false in
/-- The second inclusion `R → A ⊗[k] R`. -/
local notation "j₂" =>
  (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring) (B := R)).toRingHom

set_option quotPrecheck false in
/-- The first inclusion `R → R ⊗[k] R`. -/
local notation "ι₁" =>
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := R)).toRingHom

set_option quotPrecheck false in
/-- The second inclusion `R → R ⊗[k] R`. -/
local notation "ι₂" =>
  (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom

/-! ### Homomorphisms of rings -/

/-- For a presentation `A → R` of `k`-algebras, the inclusion of the right factor `R → A ⊗[k] R`
followed by `A ⊗[k] R → R ⊗[k] R` is the inclusion of the right factor `R → R ⊗[k] R`. -/
lemma extensionTensorLeft_comp_includeRight : (extensionTensorLeft P).comp j₂ = ι₂ := by
  ext
  simp

/-! ### The bar resolution over `A ⊗[k] R` -/

variable [Module.Projective k P.Ring]

/-- The bar resolution of `R` by projective `A ⊗[k] R`-modules, as a cochain complex: the
two-sided bar resolution of `A` tensored with `A ⊗[k] R` over `A ⊗[k] A`. -/
def extensionBarComplex : CochainComplex (ModuleCat.{u} (P.Ring ⊗[k] R)) ℤ :=
  (mapCochainComplex (extensionTensorRight P)).obj (diagonalBarResolution k P.Ring).cochainComplex

/-- The augmentation of the bar resolution of `R` by projective `A ⊗[k] R`-modules. -/
def extensionBarComplexAugmentation : extensionBarComplex P ⟶
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (extensionModule P) :=
  (diagonalBarResolution k P.Ring).mapAugmentation (extendScalars.{u, u, u}
    (extensionTensorRight P)) (extendScalarsDiagonalModuleToExtensionModule P)

/-- The diagram chase in the proof of `instQuasiIsoExtensionBarComplexAugmentation`. -/
private lemma extensionBarComplexAugmentation_diagram {𝒟 : Type*} [Category* 𝒟] {A B C D E G : 𝒟}
    (x : A ⟶ B) (y : B ⟶ C) (z : C ⟶ D) (q : B ⟶ D) (e : D ⟶ E) (s : E ⟶ G) (w : y ≫ z = q) :
    (x ≫ y) ≫ z ≫ e ≫ s = x ≫ (q ≫ e) ≫ s := by
  simp only [Category.assoc, reassoc_of% w]

/-- The augmentation of the bar resolution of `R` over `A ⊗[k] R` is, in degree zero, the one of the
bar resolution of `A` tensored with `A ⊗[k] R`, followed by the map to `R`. -/
private lemma extensionBarResolution_π_f_zero :
    (extensionBarResolution P).π.f 0 = (extendScalars.{u, u, u} (extensionTensorRight P)).map
      ((diagonalBarResolution k P.Ring).π.f 0) ≫
        extendScalarsDiagonalModuleToExtensionModule P := by
  let K := diagonalBarResolution k P.Ring
  let F := extendScalars.{u, u, u} (extensionTensorRight P)
  let s : (ChainComplex.single₀ _).obj (F.obj (diagonalModule k P.Ring)) ⟶
      (ChainComplex.single₀ _).obj (extensionModule P) :=
    (ChainComplex.single₀ _).map (extendScalarsDiagonalModuleToExtensionModule P)
  have hs : s.f 0 = extendScalarsDiagonalModuleToExtensionModule P :=
    ChainComplex.single₀_map_f_zero _
  have h₀ : ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app
      (diagonalModule k P.Ring)).f 0 = 𝟙 _ :=
    (HomologicalComplex.singleMapHomologicalComplex_hom_app_self F _ 0 _).trans
      ((congrArg (· ≫ 𝟙 _) (F.map_id _)).trans (Category.comp_id _))
  exact congrArg₂ (fun u v ↦ F.map (K.π.f 0) ≫ u ≫ v) h₀ hs |>.trans
    (congrArg (_ ≫ ·) (Category.id_comp _))

/-- The augmentation of the bar resolution of `R` over `A ⊗[k] R` is a quasi-isomorphism. -/
instance instQuasiIsoExtensionBarComplexAugmentation :
    QuasiIso (extensionBarComplexAugmentation P) := by
  let K := diagonalBarResolution k P.Ring
  let F := extendScalars.{u, u, u} (extensionTensorRight P)
  let r := extensionBarResolution P
  let t : r.cochainComplex ≅ extensionBarComplex P :=
    HomologicalComplex.mapHomologicalComplexExtendIso F K.complex ComplexShape.embeddingDownNat
  have h : t.hom ≫ extensionBarComplexAugmentation P = r.π' := by
    refine HomologicalComplex.to_single_hom_ext ?_
    have h₁ := HomologicalComplex.mapHomologicalComplexExtendIso_hom_f F K.complex
      ComplexShape.embeddingDownNat (i := 0) (i' := 0) rfl
    have h₂ := K.mapAugmentation_f_zero F (extendScalarsDiagonalModuleToExtensionModule P)
    have h₃ : F.map (K.cochainComplexXIso 0 0).inv ≫
        F.map ((K.cochainComplexXIso 0 0).hom ≫ K.π.f 0) = F.map (K.π.f 0) := by
      rw [← F.map_comp, Iso.inv_hom_id_assoc]
    have h₄ := r.π'_f_zero
    rw [extensionBarResolution_π_f_zero] at h₄
    exact (congrArg₂ (fun u v ↦ u ≫ v) h₁ h₂).trans (
      (extensionBarComplexAugmentation_diagram _ _ _ _ _ _ h₃).trans h₄.symm)
  have : QuasiIso (t.hom ≫ extensionBarComplexAugmentation P) := by
    rw [h]
    infer_instance
  exact quasiIso_of_comp_left t.hom _

/-- The bar resolution of `R` by projective `A ⊗[k] R`-modules is a K-flat complex (AxiomMath's
`CochainComplex.DerivedTensor.kFlat_of_projective_isStrictlyLE`, Stacks 064K). -/
lemma kFlat_extensionBarComplex : (extensionBarComplex P).KFlat := by
  have : (extensionBarComplex P).IsStrictlyLE 0 := by
    dsimp only [extensionBarComplex]
    infer_instance
  refine CochainComplex.DerivedTensor.kFlat_of_projective_isStrictlyLE _ 0 fun i ↦ ?_
  exact inferInstanceAs (Projective ((extendScalars.{u, u, u}
    (extensionTensorRight P)).obj ((diagonalBarResolution k P.Ring).cochainComplex.X i)))

/-- Extending the bar resolution over `A ⊗[k] R` to `R ⊗[k] R` gives the bar complex computing
$\mathcal T_{R/A}$. -/
def extendExtensionBarComplexIso :
    (mapCochainComplex (extensionTensorLeft P)).obj (extensionBarComplex P) ≅
      (mapCochainComplex (extensionTensorMap P)).obj
        (diagonalBarResolution k P.Ring).cochainComplex :=
  (NatIso.mapHomologicalComplex (extendScalarsComp'
    (extensionTensorLeft_comp_extensionTensorRight P)) (ComplexShape.up ℤ)).app _

omit [Module.Projective k P.Ring] in
/-- The morphisms `(R ⊗[k] R) ⊗ A ⟶ R` and `(A ⊗[k] R) ⊗ A ⟶ R` correspond to each other. -/
lemma extendScalarsComp'_hom_app_comp_extendScalarsDiagonalModuleHom :
    (extendScalarsComp' (extensionTensorLeft_comp_extensionTensorRight P)).hom.app
        (diagonalModule k P.Ring) ≫ extendScalarsDiagonalModuleHom P =
      (extendScalars.{u, u, u} (extensionTensorLeft P)).map
          (extendScalarsDiagonalModuleToExtensionModule P) ≫
        (extendRestrictScalarsAdj.{u, u, u} (extensionTensorLeft P)).counit.app
          (diagonalModule k R) := by
  refine extendScalars_extendScalars_hom_ext _ _ fun a ↦ ?_
  let ā : diagonalModule k R :=
    (diagonalModuleEquiv k R).symm (algebraMap P.Ring R (diagonalModuleEquiv k P.Ring a))
  have h₁ := extendScalarsComp'_hom_app_mk_one (extensionTensorLeft_comp_extensionTensorRight P)
    (diagonalModule k P.Ring) a
  have h₂ : extendScalarsDiagonalModuleHom P (ExtendScalars.mkOne (extensionTensorMap P) a) = ā :=
    (extendScalarsDiagonalModuleHom_mk P 1 a).trans (one_smul _ _)
  have h₃ : extendScalarsDiagonalModuleToExtensionModule P
      (ExtendScalars.mkOne (extensionTensorRight P) a) = ā :=
    (ExtendScalars.homEquiv_symm_mk _ (diagonalModuleToExtensionModule P) 1 a).trans
      (one_smul _ _)
  have h₄ := ExtendScalars.map_mk (extensionTensorLeft P)
    (extendScalarsDiagonalModuleToExtensionModule P) 1
      (ExtendScalars.mkOne (extensionTensorRight P) a)
  have h₅ := (ExtendScalars.counit_app_mk (extensionTensorLeft P) (diagonalModule k R) 1 ā).trans
    (one_smul _ _)
  refine ((congrArg _ h₁).trans h₂).trans (Eq.symm ?_)
  exact (congrArg _ h₄).trans ((congrArg (fun x ↦ (extendRestrictScalarsAdj.{u, u, u}
    (extensionTensorLeft P)).counit.app (diagonalModule k R)
      (ExtendScalars.mkOne (extensionTensorLeft P) x)) h₃).trans h₅)

/-- The morphism `(R ⊗[k] R) ⊗ R[0] ⟶ R[0]` induced by the action, for the extension of scalars
from `A ⊗[k] R` to `R ⊗[k] R`. -/
def extendExtensionModuleComplexHom :
    (mapCochainComplex (extensionTensorLeft P)).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (extensionModule P)) ⟶
      diagonalComplex k R :=
  (HomologicalComplex.singleMapHomologicalComplex (extendScalars.{u, u, u} (extensionTensorLeft P))
      (ComplexShape.up ℤ) 0).hom.app (extensionModule P) ≫
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
      ((extendRestrictScalarsAdj.{u, u, u} (extensionTensorLeft P)).counit.app (diagonalModule k R))

/-- The diagram chase in the proof of `extendExtensionModuleComplexHom_f_zero`. -/
private lemma extendExtensionModuleComplexHom_f_zero_diagram {𝒟 : Type*} [Category* 𝒟]
    {A B B' C D : 𝒟} (x : A ⟶ B) (s : B ⟶ B') (s' : B' ⟶ B) (c : B ⟶ C) (t : C ⟶ D)
    (w : s ≫ s' = 𝟙 _) : (x ≫ s) ≫ s' ≫ c ≫ t = x ≫ c ≫ t := by
  rw [Category.assoc, reassoc_of% w]

omit [Module.Projective k P.Ring] in
/-- In degree zero the morphism of complexes `extendExtensionModuleComplexHom P` is, up to the
identification of a module placed in degree zero with its term, the counit at the diagonal bimodule
`R` of the adjunction between extension and restriction of scalars along `A ⊗[k] R → R ⊗[k] R`. -/
lemma extendExtensionModuleComplexHom_f_zero :
    (extendExtensionModuleComplexHom P).f 0 = (extendScalars.{u, u, u} (extensionTensorLeft P)).map
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (extensionModule P)).hom ≫
      (extendRestrictScalarsAdj.{u, u, u} (extensionTensorLeft P)).counit.app (diagonalModule k R) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (diagonalModule k R)).inv := by
  have h₁ := HomologicalComplex.singleMapHomologicalComplex_hom_app_self
    (extendScalars.{u, u, u} (extensionTensorLeft P)) (ComplexShape.up ℤ) 0 (extensionModule P)
  have h₂ := HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0
    ((extendRestrictScalarsAdj.{u, u, u} (extensionTensorLeft P)).counit.app (diagonalModule k R))
  exact (congrArg₂ (fun u v ↦ u ≫ v) h₁ h₂).trans
    (extendExtensionModuleComplexHom_f_zero_diagram _ _ _ _ _ (Iso.inv_hom_id _))

omit [Module.Projective k P.Ring] in
/-- The morphism `(R ⊗[k] R) ⊗ R[0] ⟶ R[0]` sends `1 ⊗ 1` to `1`. -/
lemma extendExtensionModuleComplexHom_f_zero_mk :
    (extendExtensionModuleComplexHom P).f 0 (ExtendScalars.mkOne (extensionTensorLeft P)
        (singleMk (ρ := extensionModule P) ((diagonalModuleEquiv k R).symm 1))) =
      singleMk (ρ := diagonalModule k R) ((diagonalModuleEquiv k R).symm 1) := by
  let g := extensionTensorLeft P
  let e : extensionModule P := (diagonalModuleEquiv k R).symm 1
  let x := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (extensionModule P)
  have h₁ := congrArg (fun q ↦ q (ExtendScalars.mkOne g (x.inv e)))
    (extendExtensionModuleComplexHom_f_zero P)
  have h₂ : (extendScalars.{u, u, u} g).map x.hom (ExtendScalars.mkOne g (x.inv e)) =
      ExtendScalars.mkOne g e :=
    (ExtendScalars.map_mk g x.hom 1 (x.inv e)).trans
      (congrArg (ExtendScalars.mkOne g) (congrArg (fun q ↦ q e) x.inv_hom_id))
  have h₃ := (ExtendScalars.counit_app_mk g (diagonalModule k R) 1 e).trans (one_smul _ _)
  exact h₁.trans (congrArg (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (diagonalModule k R)).inv ((congrArg ((extendRestrictScalarsAdj.{u, u, u} g).counit.app
      (diagonalModule k R)) h₂).trans h₃))

omit [Module.Projective k P.Ring] in
/-- Every element of the `A ⊗[k] R`-module `R` is a multiple of `1` under the right action. -/
lemma exists_eq_includeRight_smul (x : extensionModule P) :
    ∃ r : R, x = j₂ r • (show extensionModule P from (diagonalModuleEquiv k R).symm 1) := by
  refine ⟨diagonalModuleEquiv k R x, (diagonalModuleEquiv k R).injective ?_⟩
  refine Eq.trans ?_ (diagonalModuleEquiv_smul
    (extensionTensorLeft P (j₂ (diagonalModuleEquiv k R x)))
      ((diagonalModuleEquiv k R).symm 1)).symm
  simp

/-- The diagram chase in the proof of
`extendExtensionBarComplexIso_hom_comp_barAugmentationComplex`. -/
private lemma barAugmentationComplex_diagram {𝒟 : Type*} [Category* 𝒟] {A B C D E F X Y : 𝒟}
    (n : A ⟶ B) (π : B ⟶ C) (e : C ⟶ D) (s : D ⟶ E) (a : A ⟶ X) (σ : X ⟶ F) (γ : F ⟶ D) (π' : A ⟶ Y)
    (e' : Y ⟶ F) (n' : Y ⟶ C) (w₁ : π' ≫ n' = n ≫ π) (w₂ : n' ≫ e = e' ≫ γ) (w₃ : a ≫ σ = π' ≫ e') :
    n ≫ π ≫ e ≫ s = a ≫ σ ≫ γ ≫ s := by
  rw [← reassoc_of% w₁, reassoc_of% w₂, reassoc_of% w₃]

/-- The augmentation of the bar complex computing $\mathcal T_{R/A}$ is the extension of scalars of
the augmentation of the bar resolution over `A ⊗[k] R`. -/
lemma extendExtensionBarComplexIso_hom_comp_barAugmentationComplex :
    (extendExtensionBarComplexIso P).hom ≫ barAugmentationComplex P =
      (mapCochainComplex (extensionTensorLeft P)).map (extensionBarComplexAugmentation P) ≫
        extendExtensionModuleComplexHom P := by
  refine HomologicalComplex.to_single_hom_ext ?_
  let K := diagonalBarResolution k P.Ring
  let G := extendScalars.{u, u, u} (extensionTensorLeft P)
  let c := extendScalarsComp' (extensionTensorLeft_comp_extensionTensorRight P)
  let p : K.cochainComplex.X 0 ⟶ diagonalModule k P.Ring :=
    (K.cochainComplexXIso 0 0).hom ≫ K.π.f 0
  have h₁ := barAugmentationComplex_f_zero P
  have h₂ : G.map ((extensionBarComplexAugmentation P).f 0) ≫
      G.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (extensionModule P)).hom =
        G.map ((extendScalars.{u, u, u} (extensionTensorRight P)).map p) ≫
          G.map (extendScalarsDiagonalModuleToExtensionModule P) := by
    rw [← G.map_comp, ← G.map_comp]
    refine congrArg G.map ((congrArg (· ≫ _) (K.mapAugmentation_f_zero
      (extendScalars.{u, u, u} (extensionTensorRight P))
        (extendScalarsDiagonalModuleToExtensionModule P))).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))
  have h₃ := extendScalarsComp'_hom_app_comp_extendScalarsDiagonalModuleHom P
  have h₄ := c.hom.naturality p
  exact (congrArg (_ ≫ ·) h₁).trans (
    (barAugmentationComplex_diagram _ _ _ _ _ _ _ _ _ _ h₄ h₃ h₂).trans
    (congrArg (_ ≫ ·) (extendExtensionModuleComplexHom_f_zero P).symm))

/-! ### The tensor product with a complex of `R`-modules -/

variable (M : CochainComplex (ModuleCat.{u} R) ℤ)

/-- The complex of `A`-modules `W = B ⊗_R M`, where `B` is the bar resolution of `R` by projective
`A ⊗[k] R`-modules. -/
def extensionBarTensor : CochainComplex (ModuleCat.{u} P.Ring) ℤ :=
  restrictTensor j₁ j₂ (extensionBarComplex P) M

/-- The isomorphism of `R ⊗_A W` with the tensor product over the right action of the bar complex
computing $\mathcal T_{R/A}$ with `M`. -/
def extendExtensionBarTensorIso :
    (mapCochainComplex φ).obj (extensionBarTensor P M) ≅
      bimoduleTensorComplex ((mapCochainComplex (extensionTensorMap P)).obj
        (diagonalBarResolution k P.Ring).cochainComplex) M :=
  extendRestrictTensorIso (isPushout_extensionTensorLeft P)
      (extensionTensorLeft_comp_includeRight P) (extensionBarComplex P) M ≪≫
    (restrictTensorFunctor ι₁ ι₂ M).mapIso (extendExtensionBarComplexIso P)

/-- The inverse of `extendExtensionBarTensorIso` is the inverse of `extendExtensionBarComplexIso`
tensored with `M`, followed by the inverse of the isomorphism of change of rings. -/
lemma extendExtensionBarTensorIso_inv : (extendExtensionBarTensorIso P M).inv =
    restrictTensorMap ι₁ ι₂ (extendExtensionBarComplexIso P).inv M ≫
      (extendRestrictTensorIso (isPushout_extensionTensorLeft P)
        (extensionTensorLeft_comp_includeRight P) (extensionBarComplex P) M).inv :=
  rfl

/-- The morphism `W ⟶ M` of complexes of `A`-modules corresponding to the morphism
`R ⊗_A W ⟶ M` induced by the augmentation of the bar complex. -/
def extensionBarTensorAugmentation : extensionBarTensor P M ⟶
    ((restrictScalars.{u, u, u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M :=
  restrictTensorTranspose (isPushout_extensionTensorLeft P)
    (extensionTensorLeft_comp_includeRight P)
    (restrictTensorMap ι₁ ι₂ ((extendExtensionBarComplexIso P).hom ≫ barAugmentationComplex P) M ≫
      (bimoduleTensorComplexDiagonalIso k M).hom)

/-- The morphism `R ⊗_A W ⟶ M` adjoint to `W ⟶ M` is induced by the augmentation of the bar
complex computing $\mathcal T_{R/A}$. -/
lemma homEquiv_symm_extensionBarTensorAugmentation :
    (((extendRestrictScalarsAdj.{u, u, u} φ).mapHomologicalComplex
        (ComplexShape.up ℤ)).homEquiv _ _).symm (extensionBarTensorAugmentation P M) =
      (extendExtensionBarTensorIso P M).hom ≫
        bimoduleTensorComplexMap (barAugmentationComplex P) M ≫
          (bimoduleTensorComplexDiagonalIso k M).hom :=
  (homEquiv_symm_restrictTensorTranspose _ _ _).trans ((congrArg (_ ≫ ·) ((congrArg (· ≫ _)
    (restrictTensorMap_comp ι₁ ι₂ _ _ M)).trans (Category.assoc _ _ _))).trans
      (Category.assoc _ _ _).symm)

/-- The isomorphism `R ⊗_R M ⟶ M` of complexes of `A`-modules, `r ⊗ m ↦ r m`, where `R` is regarded
as a module over `A ⊗[k] R`: the morphism corresponding to
`(R ⊗[k] R) ⊗ R ⊗_R M ⟶ R ⊗_R M ≅ M`. -/
def extensionModuleTensorHom : restrictTensor j₁ j₂
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (extensionModule P)) M ⟶
    ((restrictScalars.{u, u, u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M :=
  restrictTensorTranspose (isPushout_extensionTensorLeft P)
    (extensionTensorLeft_comp_includeRight P)
    (restrictTensorMap ι₁ ι₂ (extendExtensionModuleComplexHom P) M ≫
      (bimoduleTensorComplexDiagonalIso k M).hom)

omit [Module.Projective k P.Ring] in
/-- The morphism `R ⊗_R M ⟶ M` of complexes of `A`-modules is an isomorphism. -/
instance instIsIsoExtensionModuleTensorHom : IsIso (extensionModuleTensorHom P M) := by
  let hsq := isPushout_extensionTensorLeft P
  let h := extensionTensorLeft_comp_includeRight P
  let v := restrictTensorMap ι₁ ι₂ (extendExtensionModuleComplexHom P) M ≫
    (bimoduleTensorComplexDiagonalIso k M).hom
  have : IsIso (restrictTensorTranspose hsq h v) := by
    refine isIso_restrictTensorTranspose_single hsq h ((diagonalModuleEquiv k R).symm 1)
      (exists_eq_includeRight_smul P) v fun n ↦ ?_
    refine (congrArg Function.Bijective (funext fun m ↦ ?_)).mpr Function.bijective_id
    have h₁ := restrictTensorMap_f_mk ι₁ ι₂ (extendExtensionModuleComplexHom P) M 0 n n
      (zero_add n) (ExtendScalars.mkOne (extensionTensorLeft P)
        (singleMk (ρ := extensionModule P) ((diagonalModuleEquiv k R).symm 1))) m
    have h₂ := congrArg (fun x ↦ restrictTensorMk ι₁ ι₂ (diagonalComplex k R) M 0 n n
      (zero_add n) x m) (extendExtensionModuleComplexHom_f_zero_mk P)
    exact (congrArg ((bimoduleTensorComplexDiagonalIso k M).hom.f n) (h₁.trans h₂)).trans
      (bimoduleTensorComplexDiagonalIso_hom_f_mk M n m)
  exact this

/-- The morphism `W ⟶ M` is the augmentation of the bar resolution of `R` over `A ⊗[k] R` tensored
with `M`, followed by `R ⊗_R M ≅ M`. -/
lemma extensionBarTensorAugmentation_eq : extensionBarTensorAugmentation P M =
    restrictTensorMap j₁ j₂ (extensionBarComplexAugmentation P) M ≫
      extensionModuleTensorHom P M := by
  let hsq := isPushout_extensionTensorLeft P
  let h := extensionTensorLeft_comp_includeRight P
  refine (congrArg (restrictTensorTranspose hsq h) ?_).trans
    (restrictTensorMap_comp_restrictTensorTranspose hsq h _ _).symm
  exact (congrArg (· ≫ _) ((congrArg (restrictTensorMap ι₁ ι₂ · M)
    (extendExtensionBarComplexIso_hom_comp_barAugmentationComplex P)).trans
      (restrictTensorMap_comp ι₁ ι₂ _ _ M))).trans (Category.assoc _ _ _)

variable {M} (hM : M.KFlat)

include hM in
/-- The complex `W` is K-flat over `A`: `A ⊗[k] R` is flat over `A`, because `R` is projective over
`k`. -/
lemma kFlat_extensionBarTensor [Module.Projective k R] : (extensionBarTensor P M).KFlat :=
  kFlat_restrictTensor j₁ j₂ (RingHom.flat_algebraMap_iff.2 inferInstance)
    (kFlat_extensionBarComplex P) hM

include hM in
/-- The morphism `W ⟶ M` is a quasi-isomorphism. -/
lemma quasiIso_extensionBarTensorAugmentation : QuasiIso (extensionBarTensorAugmentation P M) := by
  have h := quasiIso_restrictTensorMap j₁ j₂ hM (extensionBarComplexAugmentation P)
  rw [extensionBarTensorAugmentation_eq]
  have h' : QuasiIso (extensionModuleTensorHom P M) := quasiIso_of_isIso _
  exact quasiIso_comp (hφ := h) (hφ' := h') _ _

end DCAG.CompleteIntersection
