/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensorRetract

/-!
# Extension of scalars as a tensor product of complexes

Let `μ : D → S` be a homomorphism of commutative rings with a section `i : S → D`, let `j : B → D`
be a homomorphism and `g = μ ∘ j : B → S`.  For a complex `P` of `D`-modules isomorphic to `S[0]`
and a complex `M` of `B`-modules, the tensor product `P ⊗_B M`, that is `P ⊗_D (D ⊗_B M)` with the
scalars restricted along `i`, is the extension of scalars `S ⊗_B M`.

## Main definitions

* `CochainComplex.ExtendScalars.restrictTensorExtendIso`: the isomorphism.

## Main results

* `CochainComplex.ExtendScalars.restrictTensorExtendIso_hom_f_mk`: its value on elements.
* `CochainComplex.ExtendScalars.restrictTensorExtendIso_hom_naturality`: it is natural in `M`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ModuleCat

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

variable {B D S : Type u} [CommRing B] [CommRing D] [CommRing S] {μ : D →+* S} {i : S →+* D}
  {j : B →+* D} {g : B →+* S} (hj : μ.comp j = g) (hi : μ.comp i = RingHom.id S)

/-- The isomorphism `S[0] ⊗_B M ≅ S ⊗_B M` of complexes of `S`-modules. -/
def retractTensorExtendIso (M : CochainComplex (ModuleCat.{u} B) ℤ) :
    restrictTensor i j (retractComplex μ) M ≅ (mapCochainComplex g).obj M :=
  ((ModuleCat.restrictScalars.{u, u, u} i).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (TotalTensorComplex.SingleTensor.singleTensorIso _ ((mapCochainComplex j).obj M)) ≪≫
    (retractExtendComplexIso hj hi (ComplexShape.up ℤ)).app M

/-- The isomorphism `S[0] ⊗_B M ≅ S ⊗_B M` sends `1 ⊗ m` to `1 ⊗ m`. -/
lemma retractTensorExtendIso_hom_f_mk (M : CochainComplex (ModuleCat.{u} B) ℤ) (n : ℤ)
    (m : M.X n) :
    (retractTensorExtendIso hj hi M).hom.f n (restrictTensorMk i j (retractComplex μ) M 0 n n
      (zero_add n) (singleMk (show S from 1)) m) = ExtendScalars.mk g 1 m := by
  have h₁ := singleTensorIso_hom_f_mk i (μ := μ) j M n m
  have h₂ := retractExtendComplexIso_hom_app_f hj hi (ComplexShape.up ℤ) M n
  have h₃ := retractExtendIso_hom_app_tmulOne hj hi (M.X n) m
  exact (congrArg (((retractExtendComplexIso hj hi (ComplexShape.up ℤ)).hom.app M).f n) h₁).trans
    ((congrArg (fun q ↦ q (ExtendScalars.tmulOne j (X := (ModuleCat.restrictScalars.{u, u, u}
      μ).obj (ModuleCat.of S S)) (show S from 1) m)) h₂).trans h₃)

variable {P : CochainComplex (ModuleCat.{u} D) ℤ} (θ : P ≅ retractComplex μ)

/-- For a complex `P` of `D`-modules isomorphic to `S[0]`, the isomorphism `P ⊗_B M ≅ S ⊗_B M`. -/
def restrictTensorExtendIso (M : CochainComplex (ModuleCat.{u} B) ℤ) :
    restrictTensor i j P M ≅ (mapCochainComplex g).obj M :=
  ((restrictTensorBifunctor i j).mapIso θ).app M ≪≫ retractTensorExtendIso hj hi M

variable {δ : P.X 0} (hδ : θ.hom.f 0 δ = singleMk (show S from 1))

include hδ in
/-- If `δ` in `P` corresponds to `1` in `S`, the isomorphism `P ⊗_B M ≅ S ⊗_B M` sends `δ ⊗ m` to
`1 ⊗ m`. -/
lemma restrictTensorExtendIso_hom_f_mk (M : CochainComplex (ModuleCat.{u} B) ℤ) (n : ℤ)
    (m : M.X n) :
    (restrictTensorExtendIso hj hi θ M).hom.f n
      (restrictTensorMk i j P M 0 n n (zero_add n) δ m) = ExtendScalars.mk g 1 m := by
  have h := restrictTensorMap_f_mk i j θ.hom M 0 n n (zero_add n) δ m
  rw [hδ] at h
  exact (congrArg ((retractTensorExtendIso hj hi M).hom.f n) h).trans
    (retractTensorExtendIso_hom_f_mk hj hi M n m)

include hδ in
/-- The inverse of the isomorphism `P ⊗_B M ≅ S ⊗_B M` sends `1 ⊗ m` to `δ ⊗ m`. -/
lemma restrictTensorExtendIso_inv_f_mk (M : CochainComplex (ModuleCat.{u} B) ℤ) (n : ℤ)
    (m : M.X n) :
    (restrictTensorExtendIso hj hi θ M).inv.f n (ExtendScalars.mk g 1 m) =
      restrictTensorMk i j P M 0 n n (zero_add n) δ m :=
  (congrArg ((restrictTensorExtendIso hj hi θ M).inv.f n)
    (restrictTensorExtendIso_hom_f_mk hj hi θ hδ M n m)).symm.trans
      (congrArg (fun q ↦ q (restrictTensorMk i j P M 0 n n (zero_add n) δ m))
        (HomologicalComplex.congr_hom (restrictTensorExtendIso hj hi θ M).hom_inv_id n))

/-- The diagram chase in the proof of `restrictTensorExtendIso_hom_naturality`, on elements. -/
private lemma extend_naturality_diagram {T : Type u} [Ring T] {X Y Z W : ModuleCat.{u} T}
    (u : X ⟶ Y) (v : Y ⟶ Z) (w : Z ⟶ W) (t : X ⟶ W) {x : X} {y : Y} {z : Z} {o : W} (h₁ : u x = y)
    (h₂ : v y = z) (h₃ : w z = o) (h₄ : t x = o) : (u ≫ v ≫ w) x = t x := by
  subst h₁ h₂ h₃
  exact h₄.symm

include hδ in
/-- The isomorphism `P ⊗_B M ≅ S ⊗_B M` is natural in `M`. -/
lemma restrictTensorExtendIso_hom_naturality {M M' : CochainComplex (ModuleCat.{u} B) ℤ}
    (f : M ⟶ M') :
    ((restrictTensorBifunctor i j).obj P).map f ≫ (restrictTensorExtendIso hj hi θ M').hom =
      (restrictTensorExtendIso hj hi θ M).hom ≫ (mapCochainComplex g).map f := by
  refine (Iso.inv_comp_eq (restrictTensorExtendIso hj hi θ M)).1 ?_
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.ExtendScalars.hom_ext fun m ↦ ?_
  exact extend_naturality_diagram ((restrictTensorExtendIso hj hi θ M).inv.f n)
    ((((restrictTensorBifunctor i j).obj P).map f).f n)
    ((restrictTensorExtendIso hj hi θ M').hom.f n) (((mapCochainComplex g).map f).f n)
    (restrictTensorExtendIso_inv_f_mk hj hi θ hδ M n m)
    (restrictTensorBifunctor_obj_map_f_mk i j P f 0 n n (zero_add n) δ m)
    (restrictTensorExtendIso_hom_f_mk hj hi θ hδ M' n (f.f n m))
    (ExtendScalars.map_mk g (f.f n) 1 m)

include hδ in
/-- The isomorphism `P ⊗_B M ≅ S ⊗_B M` as an isomorphism of functors of `M`. -/
def restrictTensorExtendNatIso :
    (restrictTensorBifunctor i j).obj P ≅ mapCochainComplex g :=
  NatIso.ofComponents (restrictTensorExtendIso hj hi θ)
    fun f ↦ restrictTensorExtendIso_hom_naturality hj hi θ hδ f

end CochainComplex.ExtendScalars
