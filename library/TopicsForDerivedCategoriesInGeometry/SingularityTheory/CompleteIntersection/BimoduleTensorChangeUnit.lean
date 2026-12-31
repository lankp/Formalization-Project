/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedCounitComplex
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BimoduleTensorChange
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalConnectingHomMap

/-!
# The unit of change of rings and the tensor product over the right action

Let `q : S → R` be a homomorphism of commutative `k`-algebras and `M` a K-flat complex of
`S`-modules.  Tensoring `q`, as a morphism of `S`-bimodules, over the right action with `M` gives a
morphism $M \cong S \otimes^{\mathbf L}_S M \to R \otimes^{\mathbf L}_S M \cong
R \otimes^{\mathbf L}_R (R \otimes_S M) \cong R \otimes_S M$ of `D(S)`.  It is the unit of the
adjunction between derived extension and restriction of scalars ([Lan26l, proof of Lemma 4.6]).

## Main results

* `DCAG.CompleteIntersection.bimoduleTensorChange_unit`: the statement on complexes.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 4.6.
-/

@[expose] public section

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open CochainComplex.ExtendScalars

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k S R : Type u) [CommRing k] [CommRing S] [CommRing R] [Algebra k S] [Algebra k R]
  [Algebra S R] [IsScalarTower k S R]

/-- The homomorphism `S → R`, as a morphism of complexes of `S ⊗[k] S`-modules between diagonal
bimodules in degree zero. -/
def diagonalComplexSquareMap : diagonalComplex k S ⟶
    ((tensorRestrict k S R).mapHomologicalComplex (ComplexShape.up ℤ)).obj (diagonalComplex k R) :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
      (diagonalModuleMap (IsScalarTower.toAlgHom k S R)) ≫
    (HomologicalComplex.singleMapHomologicalComplex (tensorRestrict k S R)
      (ComplexShape.up ℤ) 0).inv.app (diagonalModule k R)

/-- The diagram chase in the proof of `diagonalComplexSquareMap_f_zero`. -/
private lemma diagonalComplexSquareMap_f_zero_diagram {𝒟 : Type*} [Category* 𝒟] {A B C' D E : 𝒟}
    (x : A ⟶ B) (f : B ⟶ C') (y : D ≅ C') (g : C' ⟶ E) :
    (x ≫ f ≫ y.inv) ≫ y.hom ≫ g = x ≫ f ≫ g := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- In degree zero the morphism of complexes `diagonalComplexSquareMap k S R` is, up to the
identification of a module placed in degree zero with its term, the homomorphism `S → R` of
`S ⊗[k] S`-modules. -/
lemma diagonalComplexSquareMap_f_zero :
    (diagonalComplexSquareMap k S R).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (diagonalModule k S)).hom ≫
        diagonalModuleMap (IsScalarTower.toAlgHom k S R) ≫ (tensorRestrict k S R).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (diagonalModule k R)).inv := by
  have h₁ := HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0
    (diagonalModuleMap (IsScalarTower.toAlgHom k S R))
  have h₂ := HomologicalComplex.singleMapHomologicalComplex_inv_app_self (tensorRestrict k S R)
    (ComplexShape.up ℤ) 0 (diagonalModule k R)
  exact (congrArg₂ (fun a b ↦ a ≫ b) h₁ h₂).trans (diagonalComplexSquareMap_f_zero_diagram _ _ _ _)

/-- The diagram chase in the proof of `diagonalComplexSquareMap_f_zero_singleMk`. -/
private lemma diagonalComplexSquareMap_singleMk_diagram {T : Type u} [Ring T]
    {A B C' D : ModuleCat.{u} T} (f : A ⟶ D) (x : A ⟶ B) (c : B ⟶ C') (y : C' ⟶ D) (a : A)
    (b : B) (h₁ : f = x ≫ c ≫ y) (h₂ : x a = b) : f a = y (c b) := by
  subst h₁ h₂
  rfl

/-- The homomorphism `S → R` of diagonal bimodules, as a morphism of complexes, on elements. -/
lemma diagonalComplexSquareMap_f_zero_singleMk (r : S) :
    (diagonalComplexSquareMap k S R).f 0
        (singleMk (ρ := diagonalModule k S) ((diagonalModuleEquiv k S).symm r)) =
      (show (diagonalComplex k R).X 0 from
        singleMk (ρ := diagonalModule k R)
          ((diagonalModuleEquiv k R).symm (algebraMap S R r))) := by
  have hr : diagonalModuleMap (IsScalarTower.toAlgHom k S R) ((diagonalModuleEquiv k S).symm r) =
      (diagonalModuleEquiv k R).symm (algebraMap S R r) := by
    rw [diagonalModuleMap_apply, AddEquiv.apply_symm_apply, IsScalarTower.coe_toAlgHom']
  rw [singleMk_eq, singleMk_eq]
  exact (diagonalComplexSquareMap_singleMk_diagram _ _ _ _ _ _
    (diagonalComplexSquareMap_f_zero k S R) (congrArg (fun q ↦ q ((diagonalModuleEquiv k S).symm r))
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (diagonalModule k S)).inv_hom_id)).trans (congrArg (HomologicalComplex.singleObjXSelf
          (ComplexShape.up ℤ) 0 (diagonalModule k R)).inv.hom hr)

/-- In degree zero the morphism `diagonalComplexSquareMap k S R` sends the unit of `S` to the unit
of `R`. -/
lemma diagonalComplexSquareMap_f_zero_one :
    (diagonalComplexSquareMap k S R).f 0
        (singleMk (ρ := diagonalModule k S) ((diagonalModuleEquiv k S).symm 1)) =
      (show (diagonalComplex k R).X 0 from
        singleMk (ρ := diagonalModule k R) ((diagonalModuleEquiv k R).symm 1)) :=
  (diagonalComplexSquareMap_f_zero_singleMk k S R 1).trans (congrArg (fun r ↦
    singleMk (ρ := diagonalModule k R) ((diagonalModuleEquiv k R).symm r)) (map_one _))

/-- In `D(S ⊗[k] S)`, `diagonalComplexSquareMap` is `diagonalSquareMap`. -/
lemma diagonalSquareMap_comp_mapDerivedCategoryFactors :
    diagonalSquareMap k S R ≫ (tensorRestrict k S R).mapDerivedCategoryFactors.hom.app
        (diagonalComplex k R) =
      DerivedCategory.Q.map (diagonalComplexSquareMap k S R) := by
  let F := tensorRestrict k S R
  let c := diagonalModuleMap (IsScalarTower.toAlgHom k S R)
  have h := F.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app
    (diagonalModule k R)
  rw [diagonalSquareMap_eq, Functor.singleToMapSingle_eq]
  exact (Category.assoc _ _ _).trans ((congrArg ((DerivedCategory.singleFunctor _ 0).map c ≫ ·)
    h).trans (DerivedCategory.Q.map_comp _ _).symm)

variable {S}

omit [Algebra k R] [Algebra S R] [IsScalarTower k S R] [CommRing R] in
/-- Every element of the diagonal bimodule `S` is a multiple of `1` under the right action. -/
lemma exists_eq_includeRight_smul_diagonal (x : diagonalModule k S) :
    ∃ s : S, x = (Algebra.TensorProduct.includeRight (R := k) (A := S) (B := S)).toRingHom s •
      (diagonalModuleEquiv k S).symm 1 := by
  refine ⟨diagonalModuleEquiv k S x, (diagonalModuleEquiv k S).injective ?_⟩
  rw [diagonalModuleEquiv_smul]
  simp

/-- On complexes: the morphism `S ⊗_S M ⟶ R ⊗_S M ≅ R ⊗_R (R ⊗_S M) ≅ R ⊗_S M` induced by `S → R`
is `m ↦ 1 ⊗ m`. -/
lemma bimoduleTensorComplexChangeIso_unit (M : CochainComplex (ModuleCat.{u} S) ℤ) :
    bimoduleTensorComplexMap (diagonalComplexSquareMap k S R) M ≫
        (restrictTensorChangeIso (tensorMap_comp_includeLeft k S R)
          (tensorMap_comp_includeRight k S R) (diagonalComplex k R) M).hom ≫
          ((ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
              (bimoduleTensorComplexDiagonalIso k
                ((mapCochainComplex (algebraMap S R)).obj M)).hom =
      (bimoduleTensorComplexDiagonalIso k M).hom ≫
        ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap S R)).mapHomologicalComplex
          (ComplexShape.up ℤ)).unit.app M := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
  let e : diagonalModule k S := (diagonalModuleEquiv k S).symm 1
  let N := (mapCochainComplex (algebraMap S R)).obj M
  obtain ⟨m, rfl⟩ := restrictTensorMk_single_surjective
    (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := S) (B := S)).toRingHom
    (Algebra.TensorProduct.includeRight (R := k) (A := S) (B := S)).toRingHom (M := M) e
    (exists_eq_includeRight_smul_diagonal k) n t
  have h₁ := restrictTensorMap_f_mk
    (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := S) (B := S)).toRingHom
    (Algebra.TensorProduct.includeRight (R := k) (A := S) (B := S)).toRingHom
    (diagonalComplexSquareMap k S R) M 0 n n (zero_add n) (singleMk e) m
  have h₂ := restrictTensorChangeIso_hom_f_mk (tensorMap_comp_includeLeft k S R)
    (tensorMap_comp_includeRight k S R) (diagonalComplex k R) M 0 n n (zero_add n)
    ((diagonalComplexSquareMap k S R).f 0 (singleMk e)) m
  have h₃ := congrArg (fun x : (diagonalComplex k R).X 0 ↦ restrictTensorMk
    (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := R)).toRingHom
    (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom
    (diagonalComplex k R) N 0 n n (zero_add n) x (ModuleCat.ExtendScalars.mk (algebraMap S R) 1 m))
      (diagonalComplexSquareMap_f_zero_one k S R)
  have h₄ := bimoduleTensorComplexDiagonalIso_hom_f_mk (k := k) N n
    (ModuleCat.ExtendScalars.mk (algebraMap S R) 1 m)
  have h₅ := bimoduleTensorComplexDiagonalIso_hom_f_mk (k := k) M n m
  let d := (bimoduleTensorComplexDiagonalIso k N).hom.f n
  let f := (restrictTensorChangeIso (tensorMap_comp_includeLeft k S R)
    (tensorMap_comp_includeRight k S R) (diagonalComplex k R) M).hom.f n
  have l₁ := congrArg (fun z ↦ d (f z)) h₁
  have l₂ := congrArg d (h₂.trans h₃)
  have h₆ := (congrArg ((ModuleCat.extendRestrictScalarsAdj.{u, u, u}
    (algebraMap S R)).unit.app (M.X n)).hom h₅).trans
      (ModuleCat.ExtendScalars.unit_app_apply (algebraMap S R) m)
  exact l₁.trans (l₂.trans (h₄.trans h₆.symm))

variable {k R} in
/-- At the image in the derived category of a complex `K`, and for `M` K-flat, the isomorphism of
change of rings is the image of the isomorphism of complexes `bimoduleTensorComplexChangeIso M` at
`K`, between the identifications of its source and its target with these complexes. -/
lemma bimoduleTensorChangeIso_hom_app_Q {M : CochainComplex (ModuleCat.{u} S) ℤ} (hM : M.KFlat)
    (K : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ) :
    (bimoduleTensorChangeIso k R hM).hom.app (DerivedCategory.Q.obj K) =
      (bimoduleTensorChangeSourceIso k R hM).hom.app K ≫
        DerivedCategory.Q.map ((bimoduleTensorComplexChangeIso M).hom.app K) ≫
          (bimoduleTensorChangeTargetIso k R hM).inv.app K :=
  DerivedCategory.liftNatTrans_app_Q _ K

/-- Identities in a composition can be dropped. -/
private lemma id_comp_id_comp_id_diagram {𝒟 : Type*} [Category* 𝒟] {X Y Z : 𝒟} {x x' : X ⟶ Y}
    {y y' : Y ⟶ Z} (hx : x = x') (hy : y = y') : 𝟙 _ ≫ x ≫ 𝟙 _ ≫ y ≫ 𝟙 _ = x' ≫ y' := by
  subst hx hy
  simp only [Category.id_comp, Category.comp_id]

variable {k R} in
/-- The identification of the source of the isomorphism of change of rings with a complex, for `M`
K-flat: the restriction of scalars of `K` to `S ⊗[k] S` is taken on complexes, and its tensor
product over the right action with `M` is computed by `bimoduleTensorComplexIso`. -/
lemma bimoduleTensorChangeSourceIso_hom_app {M : CochainComplex (ModuleCat.{u} S) ℤ}
    (hM : M.KFlat) (K : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ) :
    (bimoduleTensorChangeSourceIso k R hM).hom.app K =
      ((bimoduleTensor k S).map ((tensorRestrict k S R).mapDerivedCategoryFactors.hom.app K)).app
          (DerivedCategory.Q.obj M) ≫ (bimoduleTensorComplexIso _ hM).hom := by
  exact id_comp_id_comp_id_diagram rfl (bimoduleTensorComplexNatIso_hom_app hM _)

omit [Algebra k S] [IsScalarTower k S R] in
variable {k R} in
/-- The identification of the target of the isomorphism of change of rings with a complex, for `M`
K-flat: the tensor product of `K` over the right action with the extension of scalars of `M` is
computed by `bimoduleTensorComplexIso`, and its restriction of scalars to `S` is taken on
complexes. -/
lemma bimoduleTensorChangeTargetIso_hom_app {M : CochainComplex (ModuleCat.{u} S) ℤ}
    (hM : M.KFlat) (K : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ) :
    (bimoduleTensorChangeTargetIso k R hM).hom.app K =
      (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.map
          (bimoduleTensorComplexIso K (M := (mapCochainComplex (algebraMap S R)).obj M)
            (kFlat_baseChange (algebraMap S R) M hM)).hom ≫
        (ModuleCat.restrictScalars.{u, u, u}
          (algebraMap S R)).mapDerivedCategoryFactors.hom.app _ := by
  exact id_comp_id_comp_id_diagram (congrArg
    (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.map
      (bimoduleTensorComplexNatIso_hom_app
      (M := (mapCochainComplex (algebraMap S R)).obj M)
        (kFlat_baseChange (algebraMap S R) M hM) K)) rfl

/-- The diagram chase in the proof of `bimoduleTensorChange_unit`. -/
private lemma bimoduleTensorChange_unit_diagram {𝒟 : Type*} [Category* 𝒟]
    {X X₀ Y X₁ X₂ Z W V V' V'' W' : 𝒟} (uS : X ≅ Y) (bS : X ⟶ X₀) (dS : X₀ ⟶ Y) (Uq : X ⟶ X₁)
    (Uf : X₁ ⟶ X₂) (UQ : X ⟶ X₂) (bS' : X₂ ⟶ Z) (m : X₀ ⟶ Z) (ch : Z ⟶ W) (t : V ≅ W) (rb : V ⟶ V')
    (f₁ : V' ⟶ W) (rd : V' ⟶ V'') (ru : V ⟶ V'') (f₂ : V'' ≅ W') (d' : W ⟶ W') (η : Y ⟶ W')
    (w₁ : bS ≫ dS = uS.hom) (w₂ : Uq ≫ Uf = UQ) (w₃ : UQ ≫ bS' = bS ≫ m) (w₄ : t.hom = rb ≫ f₁)
    (w₅ : ru = rb ≫ rd) (w₆ : rd ≫ f₂.hom = f₁ ≫ d') (w₇ : m ≫ ch ≫ d' = dS ≫ η) :
    uS.inv ≫ Uq ≫ ((Uf ≫ bS') ≫ ch ≫ t.inv) ≫ ru = η ≫ f₂.inv := by
  have h : t.inv ≫ ru = d' ≫ f₂.inv := by
    rw [Iso.inv_comp_eq, w₄, Category.assoc, ← reassoc_of% w₆, Iso.hom_inv_id, Category.comp_id,
      w₅]
  simp only [Category.assoc, h, reassoc_of% w₂, reassoc_of% w₃]
  rw [Iso.inv_comp_eq, ← w₁, Category.assoc, ← reassoc_of% w₇]

/-- For a K-flat complex `M` of `S`-modules, the morphism
$M \cong S \otimes^{\mathbf L}_S M \to R \otimes^{\mathbf L}_S M \cong
R \otimes^{\mathbf L}_R (R \otimes_S M) \cong R \otimes_S M$ of `D(S)` obtained by tensoring the
homomorphism `S → R` of `S`-bimodules with `M` is `m ↦ 1 ⊗ m`. -/
lemma bimoduleTensorChange_unit {M : CochainComplex (ModuleCat.{u} S) ℤ} (hM : M.KFlat) :
    (bimoduleTensorDiagonalIso k S).inv.app (DerivedCategory.Q.obj M) ≫
        ((bimoduleTensor k S).map (diagonalSquareMap k S R)).app (DerivedCategory.Q.obj M) ≫
          (bimoduleTensorChangeIso k R hM).hom.app (diagonal k R) ≫
            (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.map
              ((bimoduleTensorDiagonalIso k R).hom.app
                (DerivedCategory.Q.obj ((mapCochainComplex (algebraMap S R)).obj M))) =
      DerivedCategory.Q.map (((ModuleCat.extendRestrictScalarsAdj.{u, u, u}
          (algebraMap S R)).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app M) ≫
        (ModuleCat.restrictScalars.{u, u, u}
          (algebraMap S R)).mapDerivedCategoryFactors.inv.app _ := by
  let Q := DerivedCategory.Q (C := ModuleCat.{u} S)
  let N := (mapCochainComplex (algebraMap S R)).obj M
  have hN : CochainComplex.KFlat N := kFlat_baseChange (algebraMap S R) M hM
  let D := (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory
  let Φ := (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategoryFactors
  let U := (bimoduleTensor k S).flip.obj (Q.obj M)
  let δ := diagonalComplex k R
  let q₀ := diagonalComplexSquareMap k S R
  let dR := bimoduleTensorComplexDiagonalIso k N
  let bR := bimoduleTensorComplexIso δ hN
  let chg := (restrictTensorChangeIso (tensorMap_comp_includeLeft k S R)
    (tensorMap_comp_includeRight k S R) δ M).hom
  have e₁ := bimoduleTensorComplexIso_hom_comp_diagonal (k := k) hM
  have e₂ := (U.map_comp _ _).symm.trans
    (congrArg U.map (diagonalSquareMap_comp_mapDerivedCategoryFactors k S R))
  have e₃ := bimoduleTensorComplexIso_hom_naturality hM q₀
  have e₄ := bimoduleTensorChangeTargetIso_hom_app hM δ
  have e₅ := (congrArg D.map (bimoduleTensorComplexIso_hom_comp_diagonal (k := k) hN).symm).trans
    (D.map_comp _ _)
  have e₆ := Φ.hom.naturality dR.hom
  have e₇ := congrArg Q.map (bimoduleTensorComplexChangeIso_unit k R M)
  let t := bimoduleTensorChangeTargetIso k R hM
  have h₀ := (bimoduleTensorChangeIso_hom_app_Q hM δ).trans
    (congrArg (· ≫ _) (bimoduleTensorChangeSourceIso_hom_app hM δ))
  have e₈ := ((Q.map_comp _ _).trans (congrArg (_ ≫ ·) (Q.map_comp _ _))).symm.trans
    (e₇.trans (Q.map_comp _ _))
  exact (congrArg (fun w ↦ (bimoduleTensorDiagonalIso k S).inv.app (Q.obj M) ≫
    U.map (diagonalSquareMap k S R) ≫ w ≫ _) h₀).trans
      (bimoduleTensorChange_unit_diagram ((bimoduleTensorDiagonalIso k S).app (Q.obj M))
        _ _ _ _ _ _ _ _ (t.app δ) (D.map bR.hom) _ _ _ (Φ.app N) _ _ e₁ e₂ e₃ e₄ e₅ e₆ e₈)

end DCAG.CompleteIntersection
