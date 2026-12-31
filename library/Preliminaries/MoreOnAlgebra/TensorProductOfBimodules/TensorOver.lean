/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse
public import Preliminaries.CommutativeAlgebra.CategoryOfModules.TensorOver
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensor
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorScalarLift

/-!
# The tensor product of complexes over one ring with the action of another

Let `a : A → C` and `j : R → C` be homomorphisms of commutative rings, `Y` a complex of `C`-modules
and `M` a complex of `R`-modules.  The total complex of the double complex `Yᵖ ⊗_R M^q`, a complex
of `A`-modules through the action of `A` on `Y`, is isomorphic to the complex of `A`-modules
underlying the total tensor product `Y ⊗_C (C ⊗_R M)`, naturally in `Y` and `M`.

## Main definitions

* `CochainComplex.ExtendScalars.restrictTensorBifunctor`: the bifunctor
  `(Y, M) ↦ Y ⊗_C (C ⊗_R M)` with values in complexes of `A`-modules.
* `CochainComplex.ExtendScalars.tensorOverIsoRestrictTensor`: the isomorphism of bifunctors from
  the total complex of `Yᵖ ⊗_R M^q`.

## Main results

* `CochainComplex.ExtendScalars.ι_tensorOverTotalIso_hom`: the isomorphism on the summand
  `Yᵖ ⊗_R M^q`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ModuleCat

open CochainComplex.KFlatBifunctor HomologicalComplex₂.TotalMap

open scoped TensorProduct

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

variable {A C R : Type u} [CommRing A] [CommRing C] [CommRing R] (a : A →+* C) (j : R →+* C)

/-- The bifunctor `(Y, M) ↦ Y ⊗_C (C ⊗_R M)` from complexes of `C`-modules and complexes of
`R`-modules to complexes of `A`-modules. -/
def restrictTensorBifunctor : CochainComplex (ModuleCat.{u} C) ℤ ⥤
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
  totalBifunctor (curriedTensor (ModuleCat.{u} C)) ⋙
    (Functor.whiskeringLeft _ _ _).obj (mapCochainComplex j) ⋙
      (Functor.whiskeringRight _ _ _).obj
        ((ModuleCat.restrictScalars.{u, u, u} a).mapHomologicalComplex (ComplexShape.up ℤ))

/-- The value of the bifunctor at the complexes `Y` and `M` is `Y ⊗_R M`, that is
`restrictTensor a j Y M`. -/
@[simp]
lemma restrictTensorBifunctor_obj_obj (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((restrictTensorBifunctor a j).obj Y).obj M = restrictTensor a j Y M :=
  rfl

/-- The bifunctor `(Y, M) ↦ Y ⊗_R M` sends `y : Y ⟶ Y'` to the induced morphism
`Y ⊗_R M ⟶ Y' ⊗_R M`. -/
@[simp]
lemma restrictTensorBifunctor_map_app {Y Y' : CochainComplex (ModuleCat.{u} C) ℤ} (y : Y ⟶ Y')
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((restrictTensorBifunctor a j).map y).app M = restrictTensorMap a j y M :=
  rfl

/-- The double complex `Yᵖ ⊗_R M^q` of `A`-modules is `Yᵖ ⊗_C (C ⊗_R M^q)`. -/
def tensorOverBicomplexIso (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (((tensorOver a j).mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj Y).obj M ≅
      mapBicomplex (ModuleCat.restrictScalars.{u, u, u} a)
        ((((curriedTensor (ModuleCat.{u} C)).mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).obj Y).obj ((mapCochainComplex j).obj M)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦ HomologicalComplex.Hom.isoOfComponents
      (fun q ↦ ((tensorOverIso a j).app (Y.X p)).app (M.X q))
      fun q q' _ ↦ (((tensorOverIso a j).hom.app (Y.X p)).naturality (M.d q q')).symm)
    fun p p' _ ↦ HomologicalComplex.hom_ext _ _ fun q ↦
      (NatTrans.congr_app ((tensorOverIso a j).hom.naturality (Y.d p p')) (M.X q)).symm

/-- The total complex of `Yᵖ ⊗_R M^q` is `Y ⊗_C (C ⊗_R M)`, as a complex of `A`-modules. -/
def tensorOverTotalIso (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    totalComplex (tensorOver a j) Y M ≅ restrictTensor a j Y M :=
  HomologicalComplex₂.total.mapIso (tensorOverBicomplexIso a j Y M) (ComplexShape.up ℤ) ≪≫
    totalIso (ModuleCat.restrictScalars.{u, u, u} a) _

/-- On the summand `Yᵖ ⊗_R M^q`, the isomorphism `tensorOverTotalIso a j Y M` is the isomorphism
`Yᵖ ⊗_R M^q ≅ Yᵖ ⊗_C (C ⊗_R M^q)` followed by the inclusion into the total tensor product. -/
lemma ι_tensorOverTotalIso_hom (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (p q n : ℤ) (h : p + q = n) :
    HomologicalComplex.ιMapBifunctor Y M (tensorOver a j) (ComplexShape.up ℤ) p q n h ≫
        (tensorOverTotalIso a j Y M).hom.f n =
      ((tensorOverIso a j).hom.app (Y.X p)).app (M.X q) ≫
        (ModuleCat.restrictScalars.{u, u, u} a).map
          (HomologicalComplex.ιTensorObj Y ((mapCochainComplex j).obj M) p q n h) :=
  ιTotal_mapIso_trans_totalIso_hom (ModuleCat.restrictScalars.{u, u, u} a)
    (tensorOverBicomplexIso a j Y M) p q n h

/-- The inclusion of the summand `Yᵖ ⊗_C (C ⊗_R M^q)` is natural in `Y`. -/
lemma ι_restrictTensorMap_f {Y Y' : CochainComplex (ModuleCat.{u} C) ℤ} (y : Y ⟶ Y')
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (p q n : ℤ) (h : p + q = n) :
    (ModuleCat.restrictScalars.{u, u, u} a).map
          (HomologicalComplex.ιTensorObj Y ((mapCochainComplex j).obj M) p q n h) ≫
        (restrictTensorMap a j y M).f n =
      ((tensorExtendOver a j).map (y.f p)).app (M.X q) ≫ (ModuleCat.restrictScalars.{u, u, u} a).map
        (HomologicalComplex.ιTensorObj Y' ((mapCochainComplex j).obj M) p q n h) := by
  let L := (mapCochainComplex j).obj M
  have h₁ : HomologicalComplex.ιTensorObj Y L p q n h ≫
      (((totalBifunctor (curriedTensor (ModuleCat.{u} C))).map y).app L).f n =
        (y.f p ▷ L.X q) ≫ HomologicalComplex.ιTensorObj Y' L p q n h :=
    ιTensorObj_comp_map_left_f y L p q n h
  rw [ModuleCat.tensorExtendOver_map_app]
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg _ h₁).trans (Functor.map_comp _ _ _))

/-- The inclusion of the summand `Yᵖ ⊗_C (C ⊗_R M^q)` is natural in `M`. -/
lemma ι_restrictTensorBifunctor_obj_map_f (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    {M M' : CochainComplex (ModuleCat.{u} R) ℤ} (m : M ⟶ M') (p q n : ℤ) (h : p + q = n) :
    (ModuleCat.restrictScalars.{u, u, u} a).map
          (HomologicalComplex.ιTensorObj Y ((mapCochainComplex j).obj M) p q n h) ≫
        (((restrictTensorBifunctor a j).obj Y).map m).f n =
      ((tensorExtendOver a j).obj (Y.X p)).map (m.f q) ≫ (ModuleCat.restrictScalars.{u, u, u} a).map
        (HomologicalComplex.ιTensorObj Y ((mapCochainComplex j).obj M') p q n h) := by
  let l := (mapCochainComplex j).map m
  have h₁ : HomologicalComplex.ιTensorObj Y ((mapCochainComplex j).obj M) p q n h ≫
      (((totalBifunctor (curriedTensor (ModuleCat.{u} C))).obj Y).map l).f n =
        (Y.X p ◁ l.f q) ≫ HomologicalComplex.ιTensorObj Y ((mapCochainComplex j).obj M')
          p q n h := ιTensorObj_comp_map_right_f Y l p q n h
  rw [ModuleCat.tensorExtendOver_obj_map]
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg _ h₁).trans (Functor.map_comp _ _ _))

/-- The morphism `Y ⊗_R M ⟶ Y ⊗_R M'` of a morphism `m : M ⟶ M'` sends `y ⊗ x` to `y ⊗ m x`. -/
lemma restrictTensorBifunctor_obj_map_f_mk (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    {M M' : CochainComplex (ModuleCat.{u} R) ℤ} (m : M ⟶ M') (p q n : ℤ) (h : p + q = n) (y : Y.X p)
    (x : M.X q) :
    (((restrictTensorBifunctor a j).obj Y).map m).f n (restrictTensorMk a j Y M p q n h y x) =
      restrictTensorMk a j Y M' p q n h y (m.f q x) :=
  (congrArg (fun u ↦ u (ExtendScalars.tmulOne j y x))
    (ιTensorObj_comp_map_right_f Y ((mapCochainComplex j).map m) p q n h)).trans
      (congrArg (fun z ↦ HomologicalComplex.ιTensorObj Y ((mapCochainComplex j).obj M') p q n h
        (y ⊗ₜ[C] z)) (ExtendScalars.map_mk j (m.f q) 1 x))

/-- The diagram chase in the proofs of the naturality of `tensorOverTotalIso`. -/
private lemma tensorOverTotalIso_diagram {𝒟 : Type*} [Category* 𝒟] {X X' T T' Z Z' W W' : 𝒟}
    (i : X ⟶ T) (i' : X' ⟶ T') (t : T ⟶ T') (x : X ⟶ X') (e : T ⟶ W) (e' : T' ⟶ W') (w : W ⟶ W')
    (β : X ⟶ Z) (β' : X' ⟶ Z') (z : Z ⟶ Z') (k : Z ⟶ W) (k' : Z' ⟶ W') (h₁ : i ≫ t = x ≫ i')
    (h₂ : i ≫ e = β ≫ k) (h₃ : i' ≫ e' = β' ≫ k') (h₄ : x ≫ β' = β ≫ z) (h₅ : k ≫ w = z ≫ k') :
    i ≫ t ≫ e' = i ≫ e ≫ w := by
  rw [reassoc_of% h₁, h₃, reassoc_of% h₄, reassoc_of% h₂, h₅]

/-- The isomorphism between the total complex of `Yᵖ ⊗_R M^q` and `Y ⊗_C (C ⊗_R M)` is natural in
the complex `Y`. -/
lemma tensorOverTotalIso_hom_naturality_left {Y Y' : CochainComplex (ModuleCat.{u} C) ℤ}
    (y : Y ⟶ Y') (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((totalBifunctor (tensorOver a j)).map y).app M ≫ (tensorOverTotalIso a j Y' M).hom =
      (tensorOverTotalIso a j Y M).hom ≫ restrictTensorMap a j y M := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦
    HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦ ?_
  have h₁ : HomologicalComplex.ιMapBifunctor Y M (tensorOver a j) (ComplexShape.up ℤ) p q n h ≫
      (((totalBifunctor (tensorOver a j)).map y).app M).f n = ((tensorOver a j).map (y.f p)).app _ ≫
        HomologicalComplex.ιMapBifunctor Y' M (tensorOver a j) (ComplexShape.up ℤ) p q n h := by
    refine (HomologicalComplex.ι_mapBifunctorMap y (𝟙 M) (tensorOver a j) (ComplexShape.up ℤ)
      p q n h).trans ?_
    rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id]
    exact congrArg (_ ≫ ·) (Category.id_comp _)
  exact tensorOverTotalIso_diagram _ _ _ _ _ _ _ _ _ _ _ _ h₁
    (ι_tensorOverTotalIso_hom a j Y M p q n h) (ι_tensorOverTotalIso_hom a j Y' M p q n h)
    (NatTrans.congr_app ((tensorOverIso a j).hom.naturality (y.f p)) (M.X q))
    (ι_restrictTensorMap_f a j y M p q n h)

/-- The isomorphism between the total complex of `Yᵖ ⊗_R M^q` and `Y ⊗_C (C ⊗_R M)` is natural in
the complex `M`. -/
lemma tensorOverTotalIso_hom_naturality_right (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    {M M' : CochainComplex (ModuleCat.{u} R) ℤ} (m : M ⟶ M') :
    ((totalBifunctor (tensorOver a j)).obj Y).map m ≫ (tensorOverTotalIso a j Y M').hom =
      (tensorOverTotalIso a j Y M).hom ≫ ((restrictTensorBifunctor a j).obj Y).map m := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦
    HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦ ?_
  have h₁ : HomologicalComplex.ιMapBifunctor Y M (tensorOver a j) (ComplexShape.up ℤ) p q n h ≫
      (((totalBifunctor (tensorOver a j)).obj Y).map m).f n =
        ((tensorOver a j).obj (Y.X p)).map (m.f q) ≫
          HomologicalComplex.ιMapBifunctor Y M' (tensorOver a j) (ComplexShape.up ℤ) p q n h := by
    refine (HomologicalComplex.ι_mapBifunctorMap (𝟙 Y) m (tensorOver a j) (ComplexShape.up ℤ)
      p q n h).trans ?_
    rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  exact tensorOverTotalIso_diagram _ _ _ _ _ _ _ _ _ _ _ _ h₁
    (ι_tensorOverTotalIso_hom a j Y M p q n h) (ι_tensorOverTotalIso_hom a j Y M' p q n h)
    (((tensorOverIso a j).hom.app (Y.X p)).naturality (m.f q))
    (ι_restrictTensorBifunctor_obj_map_f a j Y m p q n h)

/-- The isomorphism between the total complex of `Yᵖ ⊗_R M^q` and `Y ⊗_C (C ⊗_R M)`, natural in the
complexes `Y` and `M`. -/
def tensorOverIsoRestrictTensor :
    totalBifunctor (tensorOver a j) ≅ restrictTensorBifunctor a j :=
  NatIso.ofComponents (fun Y ↦ NatIso.ofComponents (tensorOverTotalIso a j Y)
    fun m ↦ tensorOverTotalIso_hom_naturality_right a j Y m)
    fun y ↦ NatTrans.ext (funext fun M ↦ tensorOverTotalIso_hom_naturality_left a j y M)

/-- The components of the isomorphism of bifunctors from the total complex of `Yᵖ ⊗_R M^q` to
`Y ⊗_C (C ⊗_R M)` are the isomorphisms `tensorOverTotalIso`. -/
@[simp]
lemma tensorOverIsoRestrictTensor_hom_app_app (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((tensorOverIsoRestrictTensor a j).hom.app Y).app M = (tensorOverTotalIso a j Y M).hom :=
  rfl

end CochainComplex.ExtendScalars
