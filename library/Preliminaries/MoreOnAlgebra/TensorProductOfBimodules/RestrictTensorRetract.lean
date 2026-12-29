/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.CategoryOfModules.RetractTensor
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensorAssoc
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensorTranspose

/-!
# The unit for tensor products of complexes along a retraction

Let `μ : D → S` be a homomorphism of commutative rings with sections `i, j : S → D`.  For a complex
`M` of `S`-modules, the complex `S ⊗_S M`, formed as `S[0] ⊗_D (D ⊗_S M)` with the scalars
restricted along `i`, is `M`, by `1 ⊗ m ↦ m`.

## Main definitions

* `CochainComplex.ExtendScalars.restrictTensorRetractIso`: the isomorphism.
* `CochainComplex.ExtendScalars.restrictTensorUnitIso`: the same for a complex isomorphic to `S[0]`.

## Main results

* `CochainComplex.ExtendScalars.restrictTensorRetractIso_hom_f_mk`: its value on `1 ⊗ m`.
* `CochainComplex.ExtendScalars.restrictTensorAssocIso_hom_comp_unit`: the compatibility with the
  associativity isomorphism.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ModuleCat

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

open CochainComplex.KFlatBifunctor

variable {D S : Type u} [CommRing D] [CommRing S] {μ : D →+* S} {i j : S →+* D}
  (hj : μ.comp j = RingHom.id S) (hi : μ.comp i = RingHom.id S)

variable (μ) in
/-- The `D`-module `S`, through `μ : D → S`, as a complex in degree `0`.  An abbreviation, so that
the statements on complexes concentrated in degree `0` apply to it as they stand. -/
abbrev retractComplex : CochainComplex (ModuleCat.{u} D) ℤ :=
  (HomologicalComplex.single (ModuleCat.{u} D) (ComplexShape.up ℤ) 0).obj
    ((ModuleCat.restrictScalars.{u, u, u} μ).obj (ModuleCat.of S S))

/-- For sections `i` and `j` of `μ : D → S`, the isomorphism `S ⊗_S M ≅ M` for a complex `M` of
`S`-modules. -/
def restrictTensorRetractIso (M : CochainComplex (ModuleCat.{u} S) ℤ) :
    restrictTensor i j (retractComplex μ) M ≅ M :=
  ((ModuleCat.restrictScalars.{u, u, u} i).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (TotalTensorComplex.SingleTensor.singleTensorIso _ ((mapCochainComplex j).obj M)) ≪≫
    (retractTensorComplexIso hj hi (ComplexShape.up ℤ)).app M

section

variable {B : Type u} [CommRing B] (j : B →+* D)

variable (i) in
/-- The isomorphism between `S[0] ⊗_B M` and the termwise tensor product sends `1 ⊗ m` to
`1 ⊗ (1 ⊗ m)`. -/
lemma singleTensorIso_hom_f_mk (M : CochainComplex (ModuleCat.{u} B) ℤ) (n : ℤ) (m : M.X n) :
    (TotalTensorComplex.SingleTensor.singleTensorIso
      ((ModuleCat.restrictScalars.{u, u, u} μ).obj (ModuleCat.of S S))
        ((mapCochainComplex j).obj M)).hom.f n (restrictTensorMk i j (retractComplex μ) M 0 n n
          (zero_add n) (singleMk (show S from 1)) m) =
      ExtendScalars.tmulOne j (X := (ModuleCat.restrictScalars.{u, u, u} μ).obj (ModuleCat.of S S))
        (show S from 1) m := by
  let ρ := (ModuleCat.restrictScalars.{u, u, u} μ).obj (ModuleCat.of S S)
  let L := (mapCochainComplex j).obj M
  let e := TotalTensorComplex.SingleTensor.singleTensorIso ρ L
  let x := ExtendScalars.tmulOne j (X := ρ) (show S from 1) m
  have h₁ : e.inv.f n x = restrictTensorMk i j (retractComplex μ) M 0 n n (zero_add n)
      (singleMk (show S from 1)) m :=
    congrArg (fun q ↦ q x) (TotalTensorComplex.SingleTensor.singleTensorTermIso_inv ρ L n)
  exact (congrArg (e.hom.f n) h₁).symm.trans
    (congrArg (fun q ↦ q x) (HomologicalComplex.congr_hom e.inv_hom_id n))

end

/-- The isomorphism `S ⊗_S M ≅ M` sends `1 ⊗ m` to `m`. -/
lemma restrictTensorRetractIso_hom_f_mk (M : CochainComplex (ModuleCat.{u} S) ℤ) (n : ℤ)
    (m : M.X n) :
    (restrictTensorRetractIso hj hi M).hom.f n (restrictTensorMk i j (retractComplex μ) M 0 n n
      (zero_add n) (singleMk (show S from 1)) m) = m := by
  have h₁ := singleTensorIso_hom_f_mk i (μ := μ) j M n m
  have h₂ := retractTensorComplexIso_hom_app_f hj hi (ComplexShape.up ℤ) M n
  have h₃ := retractTensorIso_hom_app_tmulOne hj hi (M.X n) m
  exact (congrArg (((retractTensorComplexIso hj hi (ComplexShape.up ℤ)).hom.app M).f n) h₁).trans
    ((congrArg (fun q ↦ q (ExtendScalars.tmulOne j (X := (ModuleCat.restrictScalars.{u, u, u}
      μ).obj (ModuleCat.of S S)) (show S from 1) m)) h₂).trans h₃)

/-- The inverse of the isomorphism `S ⊗_S M ≅ M` sends `m` to `1 ⊗ m`. -/
lemma restrictTensorRetractIso_inv_f_apply (M : CochainComplex (ModuleCat.{u} S) ℤ) (n : ℤ)
    (m : M.X n) :
    (restrictTensorRetractIso hj hi M).inv.f n m = restrictTensorMk i j (retractComplex μ) M 0 n n
      (zero_add n) (singleMk (show S from 1)) m :=
  (congrArg ((restrictTensorRetractIso hj hi M).inv.f n)
    (restrictTensorRetractIso_hom_f_mk hj hi M n m)).symm.trans
      (congrArg (fun q ↦ q (restrictTensorMk i j (retractComplex μ) M 0 n n (zero_add n)
        (singleMk (show S from 1)) m))
          (HomologicalComplex.congr_hom (restrictTensorRetractIso hj hi M).hom_inv_id n))

section Unit

variable {P : CochainComplex (ModuleCat.{u} D) ℤ} (θ : P ≅ retractComplex μ)

/-- For a complex `P` of `D`-modules isomorphic to `S[0]`, the isomorphism `P ⊗_S M ≅ M`. -/
def restrictTensorUnitIso (M : CochainComplex (ModuleCat.{u} S) ℤ) : restrictTensor i j P M ≅ M :=
  ((restrictTensorBifunctor i j).mapIso θ).app M ≪≫ restrictTensorRetractIso hj hi M

/-- For the complex `S[0]` itself, with the identity, the isomorphism `P ⊗_S M ≅ M` is the
isomorphism `S ⊗_S M ≅ M` of `restrictTensorRetractIso`. -/
lemma restrictTensorUnitIso_refl (M : CochainComplex (ModuleCat.{u} S) ℤ) :
    restrictTensorUnitIso hj hi (Iso.refl (retractComplex μ)) M =
      restrictTensorRetractIso hj hi M :=
  Iso.ext ((congrArg (· ≫ (restrictTensorRetractIso hj hi M).hom) (NatTrans.congr_app
    ((restrictTensorBifunctor i j).map_id (retractComplex μ)) M)).trans (Category.id_comp _))

variable {δ : P.X 0} (hδ : θ.hom.f 0 δ = singleMk (show S from 1))

include hδ in
/-- If `δ` in `P` corresponds to `1` in `S`, the isomorphism `P ⊗_S M ≅ M` sends `δ ⊗ m` to `m`. -/
lemma restrictTensorUnitIso_hom_f_mk (M : CochainComplex (ModuleCat.{u} S) ℤ) (n : ℤ)
    (m : M.X n) :
    (restrictTensorUnitIso hj hi θ M).hom.f n
      (restrictTensorMk i j P M 0 n n (zero_add n) δ m) = m := by
  have h := restrictTensorMap_f_mk i j θ.hom M 0 n n (zero_add n) δ m
  rw [hδ] at h
  exact (congrArg ((restrictTensorRetractIso hj hi M).hom.f n) h).trans
    (restrictTensorRetractIso_hom_f_mk hj hi M n m)

include hδ in
/-- The inverse of the isomorphism `P ⊗_S M ≅ M` sends `m` to `δ ⊗ m`. -/
lemma restrictTensorUnitIso_inv_f_apply (M : CochainComplex (ModuleCat.{u} S) ℤ) (n : ℤ)
    (m : M.X n) :
    (restrictTensorUnitIso hj hi θ M).inv.f n m =
      restrictTensorMk i j P M 0 n n (zero_add n) δ m :=
  (congrArg ((restrictTensorUnitIso hj hi θ M).inv.f n)
    (restrictTensorUnitIso_hom_f_mk hj hi θ hδ M n m)).symm.trans
      (congrArg (fun q ↦ q (restrictTensorMk i j P M 0 n n (zero_add n) δ m))
        (HomologicalComplex.congr_hom (restrictTensorUnitIso hj hi θ M).hom_inv_id n))

include hδ in
/-- The isomorphism `P ⊗_S M ≅ M` is natural in `M`. -/
lemma restrictTensorUnitIso_hom_naturality {M M' : CochainComplex (ModuleCat.{u} S) ℤ}
    (g : M ⟶ M') :
    ((restrictTensorBifunctor i j).obj P).map g ≫ (restrictTensorUnitIso hj hi θ M').hom =
      (restrictTensorUnitIso hj hi θ M).hom ≫ g := by
  refine (Iso.inv_comp_eq (restrictTensorUnitIso hj hi θ M)).1 ?_
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
  have h₁ := restrictTensorUnitIso_inv_f_apply hj hi θ hδ M n m
  have h₂ := restrictTensorBifunctor_obj_map_f_mk i j P g 0 n n (zero_add n) δ m
  exact (congrArg (fun x ↦ (restrictTensorUnitIso hj hi θ M').hom.f n
    ((((restrictTensorBifunctor i j).obj P).map g).f n x)) h₁).trans
      ((congrArg ((restrictTensorUnitIso hj hi θ M').hom.f n) h₂).trans
        (restrictTensorUnitIso_hom_f_mk hj hi θ hδ M' n (g.f n m)))

end Unit

section Assoc

variable {B C C₁ C₂ D : Type u} [CommRing B] [CommRing C] [CommRing C₁] [CommRing C₂] [CommRing D]
  {a : B →+* C₁} {j : B →+* C₁} {a' : B →+* C₂} {j' : C →+* C₂} {i₁ : C₁ →+* D} {i₂ : C₂ →+* D}
  {e : C₂ →+* D}
  (hsq : IsPushout (CommRingCat.ofHom a') (CommRingCat.ofHom j) (CommRingCat.ofHom i₂)
    (CommRingCat.ofHom i₁))
  (ha : i₁.comp a = e.comp a') (hj : e.comp j' = i₂.comp j')
  {ν : C₁ →+* B} (hνj : ν.comp j = RingHom.id B) (hνa : ν.comp a = RingHom.id B)
  {μ : D →+* C₂} (hμi : μ.comp i₂ = RingHom.id C₂) (hμe : μ.comp e = RingHom.id C₂)
  {P : CochainComplex (ModuleCat.{u} C₁) ℤ} (θ : P ≅ retractComplex ν)
  (θ' : (mapCochainComplex i₁).obj P ≅ retractComplex μ) {δ : P.X 0}
  (hδ : θ.hom.f 0 δ = singleMk (show B from 1))
  (hδ' : θ'.hom.f 0 (ExtendScalars.mk i₁ 1 δ) = singleMk (show C₂ from 1))

include hδ hδ' in
/-- **The associativity and the unit.** For a complex `P` isomorphic to `B[0]`, the associativity
isomorphism `P ⊗_B (Q ⊗_C M) ≅ (P ⊗_B Q) ⊗_C M` followed by the unit isomorphism `P ⊗_B Q ≅ Q` is
the unit isomorphism of `Q ⊗_C M`. -/
lemma restrictTensorAssocIso_hom_comp_unit (Q : CochainComplex (ModuleCat.{u} C₂) ℤ)
    (M : CochainComplex (ModuleCat.{u} C) ℤ) :
    (restrictTensorAssocIso hsq ha hj P Q M).hom ≫
        restrictTensorMap a' j' (restrictTensorUnitIso hμi hμe θ' Q).hom M =
      (restrictTensorUnitIso hνj hνa θ (restrictTensor a' j' Q M)).hom := by
  rw [← Category.comp_id (restrictTensorUnitIso hνj hνa θ (restrictTensor a' j' Q M)).hom,
    ← Iso.inv_comp_eq]
  refine restrictTensor_hom_ext fun q r n hn y m ↦ ?_
  have h₁ := restrictTensorUnitIso_inv_f_apply hνj hνa θ hδ (restrictTensor a' j' Q M) n
    (restrictTensorMk a' j' Q M q r n hn y m)
  have h₂ := restrictTensorAssocIso_hom_f_mk hsq ha hj P Q M 0 q r q n n (zero_add q) hn
    (zero_add n) hn δ y m
  have h₃ := restrictTensorMap_f_mk a' j' (restrictTensorUnitIso hμi hμe θ' Q).hom M q r n hn
    (restrictTensorMk e i₂ ((mapCochainComplex i₁).obj P) Q 0 q q (zero_add q)
      (ExtendScalars.mk i₁ 1 δ) y) m
  have h₄ := restrictTensorUnitIso_hom_f_mk hμi hμe θ' hδ' Q q y
  have h₅ := (congrArg ((restrictTensorAssocIso hsq ha hj P Q M).hom.f n) h₁).trans h₂
  exact (congrArg ((restrictTensorMap a' j' (restrictTensorUnitIso hμi hμe θ' Q).hom M).f n)
    h₅).trans (h₃.trans (congrArg (fun z ↦ restrictTensorMk a' j' Q M q r n hn z m) h₄))

end Assoc

end CochainComplex.ExtendScalars
