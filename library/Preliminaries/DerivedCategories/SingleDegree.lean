/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Objects of the derived category with cohomology in a single degree

An object `X` of the derived category of an abelian category that is both `≥ n` and `≤ n` for
the canonical t-structure is isomorphic to its cohomology `Hⁿ(X)` placed in degree `n`
(Mathlib's `DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE`).  This file fixes the
isomorphism that induces the canonical identification on `Hⁿ`, and proves that it is natural.

## Main definitions

* `DerivedCategory.isoSingleFunctorHomology`: the isomorphism `X ≅ Hⁿ(X)[-n]`.
* `DerivedCategory.isoSingleFunctorOfHomologyIso`: the isomorphism `X ≅ M[-n]` of an
  isomorphism `Hⁿ(X) ≅ M`.

## Main results

* `DerivedCategory.homologyFunctor_map_isoSingleFunctorHomology_hom`
* `DerivedCategory.isoSingleFunctorHomology_hom_naturality`
-/

@[expose] public section

open CategoryTheory Category

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- An isomorphism `ψ : X ≅ M[-n]` in the derived category, corrected by the automorphism of
`M` it induces on cohomology: an isomorphism of `X` with its cohomology `Hⁿ(X)` in degree `n`. -/
noncomputable def isoSingleFunctorHomologyOfIso {X : DerivedCategory C} {n : ℤ} {M : C}
    (ψ : X ≅ (singleFunctor C n).obj M) :
    X ≅ (singleFunctor C n).obj ((homologyFunctor C n).obj X) :=
  ψ ≪≫ (singleFunctor C n).mapIso
    ((homologyFunctor C n).mapIso ψ ≪≫ (singleFunctorCompHomologyFunctorIso C n).app M).symm

/-- The corrected isomorphism induces the canonical identification on `Hⁿ`. -/
lemma homologyFunctor_map_isoSingleFunctorHomologyOfIso_hom {X : DerivedCategory C} {n : ℤ}
    {M : C} (ψ : X ≅ (singleFunctor C n).obj M) :
    (homologyFunctor C n).map (isoSingleFunctorHomologyOfIso ψ).hom ≫
      (singleFunctorCompHomologyFunctorIso C n).hom.app _ = 𝟙 _ := by
  have nat := (singleFunctorCompHomologyFunctorIso C n).hom.naturality
    ((homologyFunctor C n).mapIso ψ ≪≫ (singleFunctorCompHomologyFunctorIso C n).app M).inv
  calc (homologyFunctor C n).map (isoSingleFunctorHomologyOfIso ψ).hom ≫
        (singleFunctorCompHomologyFunctorIso C n).hom.app _
      = (homologyFunctor C n).map ψ.hom ≫ ((singleFunctor C n ⋙ homologyFunctor C n).map
          ((homologyFunctor C n).mapIso ψ ≪≫
            (singleFunctorCompHomologyFunctorIso C n).app M).inv ≫
          (singleFunctorCompHomologyFunctorIso C n).hom.app _) := by
        simp only [isoSingleFunctorHomologyOfIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
          Functor.map_comp, assoc, Functor.comp_map]
    _ = ((homologyFunctor C n).mapIso ψ ≪≫
          (singleFunctorCompHomologyFunctorIso C n).app M).hom ≫
        ((homologyFunctor C n).mapIso ψ ≪≫
          (singleFunctorCompHomologyFunctorIso C n).app M).inv :=
        (congrArg (_ ≫ ·) nat).trans (assoc _ _ _).symm
    _ = 𝟙 _ := Iso.hom_inv_id _

/-- An object of the derived category with cohomology only in degree `n` is isomorphic to its
cohomology `Hⁿ(X)` placed in degree `n`; the isomorphism is the one inducing the canonical
identification on `Hⁿ`, which makes it natural in `X`. -/
noncomputable def isoSingleFunctorHomology (X : DerivedCategory C) (n : ℤ) [X.IsGE n]
    [X.IsLE n] : X ≅ (singleFunctor C n).obj ((homologyFunctor C n).obj X) :=
  isoSingleFunctorHomologyOfIso
    (exists_iso_singleFunctor_obj_of_isGE_of_isLE X n).choose_spec.some

/-- The isomorphism `X ≅ Hⁿ(X)[-n]` induces the canonical identification on `Hⁿ`. -/
@[reassoc]
lemma homologyFunctor_map_isoSingleFunctorHomology_hom (X : DerivedCategory C) (n : ℤ)
    [X.IsGE n] [X.IsLE n] :
    (homologyFunctor C n).map (isoSingleFunctorHomology X n).hom ≫
      (singleFunctorCompHomologyFunctorIso C n).hom.app _ = 𝟙 _ :=
  homologyFunctor_map_isoSingleFunctorHomologyOfIso_hom _

/-- A morphism between objects in degree `n` is determined by the map it induces on `Hⁿ`. -/
lemma singleFunctor_map_homologyFunctor_map_eq_self {M N : C} {n : ℤ}
    (u : (singleFunctor C n).obj M ⟶ (singleFunctor C n).obj N) :
    (singleFunctor C n).map ((singleFunctorCompHomologyFunctorIso C n).inv.app M ≫
      (homologyFunctor C n).map u ≫ (singleFunctorCompHomologyFunctorIso C n).hom.app N) = u := by
  obtain ⟨g, rfl⟩ := (singleFunctor C n).map_surjective u
  have nat := (singleFunctorCompHomologyFunctorIso C n).hom.naturality g
  exact congrArg (singleFunctor C n).map
    ((congrArg (_ ≫ ·) nat).trans (Iso.inv_hom_id_app_assoc _ _ _))

/-- The isomorphism `X ≅ Hⁿ(X)[-n]` is natural in `X`. -/
lemma isoSingleFunctorHomology_hom_naturality {X Y : DerivedCategory C} (n : ℤ) [X.IsGE n]
    [X.IsLE n] [Y.IsGE n] [Y.IsLE n] (f : X ⟶ Y) :
    f ≫ (isoSingleFunctorHomology Y n).hom =
      (isoSingleFunctorHomology X n).hom ≫
        (singleFunctor C n).map ((homologyFunctor C n).map f) := by
  have hX := homologyFunctor_map_isoSingleFunctorHomology_hom X n
  have hY := homologyFunctor_map_isoSingleFunctorHomology_hom Y n
  have hX' : (singleFunctorCompHomologyFunctorIso C n).inv.app _ ≫
      (homologyFunctor C n).map (isoSingleFunctorHomology X n).inv = 𝟙 _ :=
    calc (singleFunctorCompHomologyFunctorIso C n).inv.app _ ≫
          (homologyFunctor C n).map (isoSingleFunctorHomology X n).inv
        = (singleFunctorCompHomologyFunctorIso C n).inv.app _ ≫
            (homologyFunctor C n).map (isoSingleFunctorHomology X n).inv ≫
              (homologyFunctor C n).map (isoSingleFunctorHomology X n).hom ≫
                (singleFunctorCompHomologyFunctorIso C n).hom.app _ := by rw [hX, comp_id]
      _ = (singleFunctorCompHomologyFunctorIso C n).inv.app _ ≫
            (singleFunctorCompHomologyFunctorIso C n).hom.app _ := by
          rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, id_comp]
      _ = 𝟙 _ := Iso.inv_hom_id_app _ _
  have h : (singleFunctorCompHomologyFunctorIso C n).inv.app _ ≫
      (homologyFunctor C n).map ((isoSingleFunctorHomology X n).inv ≫ f ≫
        (isoSingleFunctorHomology Y n).hom) ≫
          (singleFunctorCompHomologyFunctorIso C n).hom.app _ = (homologyFunctor C n).map f := by
    rw [Functor.map_comp, Functor.map_comp, assoc, assoc, hY, comp_id, reassoc_of% hX']
  have key := singleFunctor_map_homologyFunctor_map_eq_self
    ((isoSingleFunctorHomology X n).inv ≫ f ≫ (isoSingleFunctorHomology Y n).hom)
  rw [h] at key
  rw [key, Iso.hom_inv_id_assoc]

/-- For an object `X` with cohomology only in degree `n` and an isomorphism `φ : Hⁿ(X) ≅ M`, the
isomorphism `X ≅ M[-n]` inducing `φ` on `Hⁿ`. -/
noncomputable def isoSingleFunctorOfHomologyIso (X : DerivedCategory C) (n : ℤ) [X.IsGE n]
    [X.IsLE n] {M : C} (φ : (homologyFunctor C n).obj X ≅ M) :
    X ≅ (singleFunctor C n).obj M :=
  isoSingleFunctorHomology X n ≪≫ (singleFunctor C n).mapIso φ

/-- For `X` with cohomology only in degree `n` and an isomorphism $\varphi\colon H^n(X)\cong M$, the
isomorphism $X\cong M[-n]$ is the composite of the canonical isomorphism $X\cong H^n(X)[-n]$ and
$\varphi[-n]$. -/
lemma isoSingleFunctorOfHomologyIso_hom (X : DerivedCategory C) (n : ℤ) [X.IsGE n]
    [X.IsLE n] {M : C} (φ : (homologyFunctor C n).obj X ≅ M) :
    (isoSingleFunctorOfHomologyIso X n φ).hom =
      (isoSingleFunctorHomology X n).hom ≫ (singleFunctor C n).map φ.hom :=
  rfl

/-- The isomorphisms `X ≅ M[-n]` are natural in `X` and in the isomorphism `Hⁿ(X) ≅ M`. -/
@[reassoc]
lemma isoSingleFunctorOfHomologyIso_hom_naturality {X Y : DerivedCategory C} (n : ℤ) [X.IsGE n]
    [X.IsLE n] [Y.IsGE n] [Y.IsLE n] (f : X ⟶ Y) {M N : C}
    (φ : (homologyFunctor C n).obj X ≅ M) (ψ : (homologyFunctor C n).obj Y ≅ N) (m : M ⟶ N)
    (h : (homologyFunctor C n).map f ≫ ψ.hom = φ.hom ≫ m) :
    f ≫ (isoSingleFunctorOfHomologyIso Y n ψ).hom =
      (isoSingleFunctorOfHomologyIso X n φ).hom ≫ (singleFunctor C n).map m := by
  simp only [isoSingleFunctorOfHomologyIso_hom, assoc]
  rw [reassoc_of% isoSingleFunctorHomology_hom_naturality n f, ← Functor.map_comp,
    ← Functor.map_comp, h]

end DerivedCategory
