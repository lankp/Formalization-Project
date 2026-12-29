/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Additive
public import Preliminaries.CommutativeAlgebra.CategoryOfModules.ChangeOfRings

/-!
# Tensor products over a ring with two sections

Let `μ : D → S` be a homomorphism of commutative rings with two sections `i, j : S → D`.  For an
`S`-module `N`, the `S`-module `S ⊗[D] (D ⊗[S] N)`, where `D` is an `S`-algebra through `j` in the
inner tensor product and `S` acts through `i` on the outer one, is `N`.  The example is
`D = S ⊗[k] S` with its two inclusions and the multiplication.

## Main definitions

* `ModuleCat.ExtendScalars.tmulOne`: the element `x ⊗ (1 ⊗ m)` of `X ⊗[D] (D ⊗[S] N)`.
* `ModuleCat.tensorLeftRestrictIso`: `S ⊗[D] X` as an extension of scalars.
* `ModuleCat.retractTensorIso`: the isomorphism with `N`.
* `ModuleCat.retractExtendIso`: the isomorphism with `S ⊗[B] N` for `j : B → D` which need not be a
  section.

## Main results

* `ModuleCat.retractTensorIso_hom_app_tmulOne`: it sends `1 ⊗ (1 ⊗ m)` to `m`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace ModuleCat

variable {D S : Type u} [CommRing D] [CommRing S]

/-- For a ring homomorphism `j : S → D`, a `D`-module `X` and an `S`-module `N`, the element
`x ⊗ (1 ⊗ m)` of `X ⊗[D] (D ⊗[S] N)`. -/
def ExtendScalars.tmulOne (j : S →+* D) {X : ModuleCat.{u} D} {N : ModuleCat.{u} S} (x : X)
    (m : N) : (X ⊗ (extendScalars.{u, u, u} j).obj N : ModuleCat.{u} D) :=
  x ⊗ₜ[D] ExtendScalars.mk j 1 m

variable (μ : D →+* S)

/-- Tensoring a `D`-module with `S` is extending its scalars along `μ : D → S` and restricting
them back. -/
def tensorLeftRestrictIso :
    tensorLeft ((restrictScalars.{u, u, u} μ).obj (ModuleCat.of S S)) ≅
      extendScalars.{u, u, u} μ ⋙ restrictScalars.{u, u, u} μ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm

section Extend

variable {μ} {B : Type u} [CommRing B] {i : S →+* D} {j : B →+* D} {g : B →+* S}
  (hj : μ.comp j = g) (hi : μ.comp i = RingHom.id S)

/-- For a homomorphism `μ : D → S` with a section `i : S → D`, a homomorphism `j : B → D` with
`μ ∘ j = g` and a `B`-module `N`, the `S`-module `S ⊗[D] (D ⊗[B] N)` is the extension of scalars of
`N` along `g`. -/
def retractExtendIso :
    extendScalars.{u, u, u} j ⋙ tensorLeft ((restrictScalars.{u, u, u} μ).obj (ModuleCat.of S S)) ⋙
        restrictScalars.{u, u, u} i ≅ extendScalars.{u, u, u} g :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (tensorLeftRestrictIso μ) _) ≪≫
    Functor.isoWhiskerLeft (extendScalars j) (Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((extendScalarsComp _ _).symm ≪≫ eqToIso (congrArg extendScalars hj))
      _ ≪≫
    Functor.isoWhiskerLeft _ ((restrictScalarsComp' _ _ _ hi.symm).symm ≪≫
      restrictScalarsId' _ rfl) ≪≫ Functor.rightUnitor _

/-- The isomorphism `S ⊗[D] (D ⊗[B] N) ≅ S ⊗[B] N` sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ m`. -/
lemma retractExtendIso_hom_app_tmulOne (N : ModuleCat.{u} B) (m : N) :
    (retractExtendIso hj hi).hom.app N
      (ExtendScalars.tmulOne j (X := (restrictScalars.{u, u, u} μ).obj (ModuleCat.of S S))
        (show S from 1) m) = ExtendScalars.mk g 1 m := by
  have h₁ := extendScalarsComp_inv_app_mk_one j μ N m
  have h₂ := eqToHom_extendScalars_app_mk hj N 1 m
  refine Eq.trans ?_ h₂
  refine Eq.trans ?_ (congrArg _ h₁)
  rfl

/-- The isomorphism `S ⊗[D] (D ⊗[B] M) ≅ S ⊗[B] M` for a complex `M` of `B`-modules, in each
degree. -/
def retractExtendComplexIso {ι : Type*} (c : ComplexShape ι) :
    (extendScalars.{u, u, u} j).mapHomologicalComplex c ⋙
        (tensorLeft
          ((restrictScalars.{u, u, u} μ).obj (ModuleCat.of S S))).mapHomologicalComplex c ⋙
        (restrictScalars.{u, u, u} i).mapHomologicalComplex c ≅
      (extendScalars.{u, u, u} g).mapHomologicalComplex c :=
  Functor.isoWhiskerLeft _ (Functor.mapHomologicalComplexCompIso (Iso.refl _) _) ≪≫
    Functor.mapHomologicalComplexCompIso (retractExtendIso hj hi) _

/-- The isomorphism `S ⊗[D] (D ⊗[B] M) ≅ S ⊗[B] M` for a complex `M` of `B`-modules is in degree `n`
the isomorphism for the module `M_n`. -/
lemma retractExtendComplexIso_hom_app_f {ι : Type*} (c : ComplexShape ι)
    (M : HomologicalComplex (ModuleCat.{u} B) c) (n : ι) :
    ((retractExtendComplexIso hj hi c).hom.app M).f n =
      (retractExtendIso hj hi).hom.app (M.X n) := by
  simp only [retractExtendComplexIso, Iso.trans_hom, NatTrans.comp_app, HomologicalComplex.comp_f]
  exact Category.id_comp _

end Extend

variable {μ} {i j : S →+* D} (hj : μ.comp j = RingHom.id S) (hi : μ.comp i = RingHom.id S)

/-- For a homomorphism `μ : D → S` with sections `i, j : S → D` and an `S`-module `N`, the
`S`-module `S ⊗[D] (D ⊗[S] N)` is `N`. -/
def retractTensorIso :
    extendScalars.{u, u, u} j ⋙ tensorLeft ((restrictScalars.{u, u, u} μ).obj (ModuleCat.of S S)) ⋙
        restrictScalars.{u, u, u} i ≅ 𝟭 (ModuleCat.{u} S) :=
  retractExtendIso hj hi ≪≫ extendScalarsId S

/-- The isomorphism `S ⊗[D] (D ⊗[S] N) ≅ N` sends `1 ⊗ (1 ⊗ m)` to `m`. -/
lemma retractTensorIso_hom_app_tmulOne (N : ModuleCat.{u} S) (m : N) :
    (retractTensorIso hj hi).hom.app N
      (ExtendScalars.tmulOne j (X := (restrictScalars.{u, u, u} μ).obj (ModuleCat.of S S))
        (show S from 1) m) = m :=
  (congrArg ((extendScalarsId S).hom.app N) (retractExtendIso_hom_app_tmulOne hj hi N m)).trans
    (extendScalarsId_hom_app_one_tmul N m)

/-- The isomorphism `S ⊗[D] (D ⊗[S] M) ≅ M` for a complex `M` of `S`-modules, in each degree. -/
def retractTensorComplexIso {ι : Type*} (c : ComplexShape ι) :
    (extendScalars.{u, u, u} j).mapHomologicalComplex c ⋙
        (tensorLeft
          ((restrictScalars.{u, u, u} μ).obj (ModuleCat.of S S))).mapHomologicalComplex c ⋙
        (restrictScalars.{u, u, u} i).mapHomologicalComplex c ≅
      𝟭 (HomologicalComplex (ModuleCat.{u} S) c) :=
  Functor.isoWhiskerLeft _ (Functor.mapHomologicalComplexCompIso (Iso.refl _) _) ≪≫
    Functor.mapHomologicalComplexCompIso (retractTensorIso hj hi) _ ≪≫
    Functor.mapHomologicalComplexIdIso _ _

/-- The isomorphism `S ⊗[D] (D ⊗[S] M) ≅ M` for a complex `M` of `S`-modules is in degree `n` the
isomorphism for the module `M_n`. -/
lemma retractTensorComplexIso_hom_app_f {ι : Type*} (c : ComplexShape ι)
    (M : HomologicalComplex (ModuleCat.{u} S) c) (n : ι) :
    ((retractTensorComplexIso hj hi c).hom.app M).f n =
      (retractTensorIso hj hi).hom.app (M.X n) := by
  simp only [retractTensorComplexIso, Iso.trans_hom, NatTrans.comp_app, HomologicalComplex.comp_f]
  exact (Category.id_comp _).trans (Category.comp_id _)

end ModuleCat
