/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.CategoryOfModules.BaseChange
public import Preliminaries.CommutativeAlgebra.CategoryOfModules.RetractTensor
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorComparisonOneVariable
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.Monoidal

/-!
# Associativity of tensor products of complexes along a pushout of rings

Let `a : A → C` and `j : R → C` be homomorphisms of commutative rings, `Y` a complex of `C`-modules
and `M` a complex of `R`-modules.  The tensor product `Y ⊗_R M` is a complex of `A`-modules,
realized as the total tensor product over `C` of `Y` and `C ⊗_R M`.  For a pushout square with sides
`f : A → B`, `a : A → C`, `g : C → D`, `b : B → D` there is an isomorphism
`B ⊗_A (Y ⊗_R M) ≅ (D ⊗_C Y) ⊗_R M` of complexes of `B`-modules, natural in `Y`.

## Main definitions

* `CochainComplex.ExtendScalars.restrictTensor`: the complex `Y ⊗_R M` of `A`-modules.
* `CochainComplex.ExtendScalars.extendRestrictTensorIso`: the associativity isomorphism.

## Main results

* `CochainComplex.ExtendScalars.extendRestrictTensorIso_hom_naturality`: naturality in `Y`.
* `CochainComplex.ExtendScalars.extendRestrictTensorIso_hom_f_mk`: the value on pure tensors.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ModuleCat

open scoped TensorProduct

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

open CochainComplex.KFlatBifunctor

/-- The inclusion of the summand `K^p ⊗ L^q` of the total tensor product is natural in `L`. -/
lemma ιTensorObj_comp_map_right_f {S : Type u} [CommRing S] (K : CochainComplex (ModuleCat.{u} S) ℤ)
    {L L' : CochainComplex (ModuleCat.{u} S) ℤ} (l : L ⟶ L') (p q n : ℤ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj K L p q n h ≫
        (((totalBifunctor (curriedTensor (ModuleCat.{u} S))).obj K).map l).f n =
      (K.X p ◁ l.f q) ≫ HomologicalComplex.ιTensorObj K L' p q n h := by
  refine (HomologicalComplex.ι_mapBifunctorMap (𝟙 K) l (curriedTensor _) (ComplexShape.up ℤ)
    p q n h).trans ?_
  rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The inclusion of the summand `K^p ⊗ L^q` of the total tensor product is natural in `K`. -/
lemma ιTensorObj_comp_map_left_f {S : Type u} [CommRing S]
    {K K' : CochainComplex (ModuleCat.{u} S) ℤ} (g : K ⟶ K')
    (L : CochainComplex (ModuleCat.{u} S) ℤ) (p q n : ℤ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj K L p q n h ≫
        (((totalBifunctor (curriedTensor (ModuleCat.{u} S))).map g).app L).f n =
      (g.f p ▷ L.X q) ≫ HomologicalComplex.ιTensorObj K' L p q n h := by
  refine (HomologicalComplex.ι_mapBifunctorMap g (𝟙 L) (curriedTensor _) (ComplexShape.up ℤ)
    p q n h).trans ?_
  rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id]
  exact congrArg (_ ≫ ·) (Category.id_comp _)

section Definition

variable {A C R : Type u} [CommRing A] [CommRing C] [CommRing R] (a : A →+* C) (j : R →+* C)

/-- For ring homomorphisms `a : A → C` and `j : R → C`, the tensor product `Y ⊗_R M` of a complex
`Y` of `C`-modules and a complex `M` of `R`-modules, as a complex of `A`-modules: the restriction
of the total tensor product over `C` of `Y` and `C ⊗_R M`. -/
def restrictTensor (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) : CochainComplex (ModuleCat.{u} A) ℤ :=
  ((restrictScalars.{u, u, u} a).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (totalComplex (curriedTensor (ModuleCat.{u} C)) Y ((mapCochainComplex j).obj M))

/-- The morphism `Y ⊗_R M ⟶ Y' ⊗_R M` of complexes of `A`-modules induced by `Y ⟶ Y'`. -/
def restrictTensorMap {Y Y' : CochainComplex (ModuleCat.{u} C) ℤ} (y : Y ⟶ Y')
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    restrictTensor a j Y M ⟶ restrictTensor a j Y' M :=
  ((restrictScalars.{u, u, u} a).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (((totalBifunctor (curriedTensor (ModuleCat.{u} C))).map y).app ((mapCochainComplex j).obj M))

/-- The morphism `Y ⊗_R M ⟶ Y'' ⊗_R M` induced by a composite `Y ⟶ Y' ⟶ Y''` is the composite of the
induced morphisms. -/
lemma restrictTensorMap_comp {Y Y' Y'' : CochainComplex (ModuleCat.{u} C) ℤ} (y : Y ⟶ Y')
    (y' : Y' ⟶ Y'') (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    restrictTensorMap a j (y ≫ y') M = restrictTensorMap a j y M ≫ restrictTensorMap a j y' M :=
  (congrArg _ (NatTrans.congr_app (Functor.map_comp _ y y') _)).trans (Functor.map_comp _ _ _)

/-- The functor `Y ↦ Y ⊗_R M` from complexes of `C`-modules to complexes of `A`-modules. -/
def restrictTensorFunctor (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    CochainComplex (ModuleCat.{u} C) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
  (totalBifunctor (curriedTensor (ModuleCat.{u} C))).flip.obj ((mapCochainComplex j).obj M) ⋙
    (restrictScalars.{u, u, u} a).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The value at `Y` of the functor `Y ↦ Y ⊗_R M` is the complex `Y ⊗_R M` of `A`-modules. -/
@[simp]
lemma restrictTensorFunctor_obj (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (Y : CochainComplex (ModuleCat.{u} C) ℤ) :
    (restrictTensorFunctor a j M).obj Y = restrictTensor a j Y M :=
  rfl

/-- The functor `Y ↦ Y ⊗_R M` sends `y : Y ⟶ Y'` to the induced morphism `Y ⊗_R M ⟶ Y' ⊗_R M`. -/
@[simp]
lemma restrictTensorFunctor_map (M : CochainComplex (ModuleCat.{u} R) ℤ)
    {Y Y' : CochainComplex (ModuleCat.{u} C) ℤ} (y : Y ⟶ Y') :
    (restrictTensorFunctor a j M).map y = restrictTensorMap a j y M :=
  rfl

/-- The functor `Y ↦ Y ⊗_R M` commutes with the shifts. -/
instance instCommShiftRestrictTensorFunctor (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (restrictTensorFunctor a j M).CommShift ℤ :=
  inferInstanceAs (((totalBifunctor (curriedTensor (ModuleCat.{u} C))).flip.obj
    ((mapCochainComplex j).obj M) ⋙
      (restrictScalars.{u, u, u} a).mapHomologicalComplex (ComplexShape.up ℤ)).CommShift ℤ)

/-- The element `y ⊗ (1 ⊗ m)` of `Y ⊗_R M`, for `y` of degree `p` and `m` of degree `q`. -/
def restrictTensorMk (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (p q n : ℤ) (h : p + q = n) (y : Y.X p) (m : M.X q) :
    (restrictTensor a j Y M).X n :=
  HomologicalComplex.ιTensorObj Y ((mapCochainComplex j).obj M) p q n h
    (ExtendScalars.tmulOne j y m)

/-- The morphism `Y ⊗_R M ⟶ Y' ⊗_R M` induced by `y : Y ⟶ Y'` sends `x ⊗ m` to `y(x) ⊗ m`. -/
lemma restrictTensorMap_f_mk {Y Y' : CochainComplex (ModuleCat.{u} C) ℤ} (y : Y ⟶ Y')
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (p q n : ℤ) (h : p + q = n) (x : Y.X p)
    (m : M.X q) :
    (restrictTensorMap a j y M).f n (restrictTensorMk a j Y M p q n h x m) =
      restrictTensorMk a j Y' M p q n h (y.f p x) m := by
  let L := (mapCochainComplex j).obj M
  have h₁ : HomologicalComplex.ιTensorObj Y L p q n h ≫
      (((totalBifunctor (curriedTensor (ModuleCat.{u} C))).map y).app L).f n =
        (y.f p ▷ L.X q) ≫ HomologicalComplex.ιTensorObj Y' L p q n h :=
    ιTensorObj_comp_map_left_f y L p q n h
  exact congrArg (fun r ↦ r (x ⊗ₜ[C] ExtendScalars.mk j 1 m)) h₁

/-- The isomorphism `Y⟦s⟧ ⊗_R M ≅ (Y ⊗_R M)⟦s⟧`. -/
def restrictTensorShiftIso (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (s : ℤ) :
    restrictTensor a j (Y⟦s⟧) M ≅ (restrictTensor a j Y M)⟦s⟧ :=
  ((restrictTensorFunctor a j M).commShiftIso s).app Y

/-- In each degree the isomorphism `Y⟦s⟧ ⊗_R M ≅ (Y ⊗_R M)⟦s⟧` is the restriction of scalars of the
isomorphism `Y⟦s⟧ ⊗_C (C ⊗_R M) ≅ (Y ⊗_C (C ⊗_R M))⟦s⟧` of total tensor products over `C`. -/
lemma restrictTensorShiftIso_hom_f (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (s n : ℤ) :
    (restrictTensorShiftIso a j Y M s).hom.f n = (restrictScalars.{u, u, u} a).map
      ((mapBifunctorShift₁Iso Y ((mapCochainComplex j).obj M)
        (curriedTensor (ModuleCat.{u} C)) s).hom.f n) := by
  have h := HomologicalComplex.congr_hom (Functor.commShiftIso_comp_hom_app
    ((totalBifunctor (curriedTensor (ModuleCat.{u} C))).flip.obj ((mapCochainComplex j).obj M))
    ((restrictScalars.{u, u, u} a).mapHomologicalComplex (ComplexShape.up ℤ)) s Y) n
  exact h.trans (Category.comp_id _)

/-- The isomorphism `Y⟦s⟧ ⊗_R M ≅ (Y ⊗_R M)⟦s⟧` sends `y ⊗ m` to `y ⊗ m`. -/
lemma restrictTensorShiftIso_hom_f_mk (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (s p q n : ℤ) (h : p + q = n) (y : (Y⟦s⟧).X p)
    (m : M.X q) :
    (restrictTensorShiftIso a j Y M s).hom.f n (restrictTensorMk a j (Y⟦s⟧) M p q n h y m) =
      (show ((restrictTensor a j Y M)⟦s⟧).X n from
        restrictTensorMk a j Y M (p + s) q (n + s) (by lia) (show Y.X (p + s) from y) m) := by
  let L := (mapCochainComplex j).obj M
  have h₁ := CochainComplex.ι_mapBifunctorShift₁Iso_hom_f Y L (curriedTensor (ModuleCat.{u} C)) s
    p q n h (p + s) (n + s) rfl rfl
  have hx : (shiftFunctorObjXIso Y s p (p + s) rfl).hom = 𝟙 _ := rfl
  have hx' : (shiftFunctorObjXIso (mapBifunctor Y L (curriedTensor (ModuleCat.{u} C))) s n (n + s)
      rfl).inv = 𝟙 _ := rfl
  rw [hx, hx', Category.comp_id, CategoryTheory.Functor.map_id, NatTrans.id_app] at h₁
  have h₂ := h₁.trans (Category.id_comp _)
  rw [restrictTensorShiftIso_hom_f]
  exact congrArg (fun r ↦ r (ExtendScalars.tmulOne j y m)) h₂

end Definition

variable {A B C D R : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing R]
  {f : A →+* B} {a : A →+* C} {g : C →+* D} {b : B →+* D} {j : R →+* C} {i : R →+* D}

/-- For a complex `T` of `C`-modules, the base change isomorphism `B ⊗_A T ≅ D ⊗_C T` of a pushout
square, in each degree. -/
def extendRestrictIso
    (hsq : IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom f) (CommRingCat.ofHom g)
      (CommRingCat.ofHom b)) (T : CochainComplex (ModuleCat.{u} C) ℤ) :
    (mapCochainComplex f).obj
        (((restrictScalars.{u, u, u} a).mapHomologicalComplex (ComplexShape.up ℤ)).obj T) ≅
      ((restrictScalars.{u, u, u} b).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((mapCochainComplex g).obj T) :=
  (NatIso.mapHomologicalComplex (extendScalarsBaseChangeIso a f g b hsq) (ComplexShape.up ℤ)).app T

/-- For a pushout square of commutative rings, the base change isomorphism `B ⊗_A T ≅ D ⊗_C T` is
natural in the complex `T` of `C`-modules. -/
lemma extendRestrictIso_hom_naturality
    (hsq : IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom f) (CommRingCat.ofHom g)
      (CommRingCat.ofHom b)) {T T' : CochainComplex (ModuleCat.{u} C) ℤ} (t : T ⟶ T') :
    (mapCochainComplex f).map (((restrictScalars.{u, u, u} a).mapHomologicalComplex
        (ComplexShape.up ℤ)).map t) ≫ (extendRestrictIso hsq T').hom =
      (extendRestrictIso hsq T).hom ≫
        ((restrictScalars.{u, u, u} b).mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((mapCochainComplex g).map t) :=
  (NatIso.mapHomologicalComplex (extendScalarsBaseChangeIso a f g b hsq)
    (ComplexShape.up ℤ)).hom.naturality t

/-- The isomorphism `D ⊗_C (Y ⊗_C (C ⊗_R M)) ≅ (D ⊗_C Y) ⊗_D (D ⊗_R M)` of complexes of
`D`-modules, for `R → C → D`: AxiomMath's `extendScalarsMonoidalIso` followed by
`D ⊗_C (C ⊗_R M) ≅ D ⊗_R M`. -/
def extendTotalComplexIso (h : g.comp j = i) (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (mapCochainComplex g).obj
        (totalComplex (curriedTensor (ModuleCat.{u} C)) Y ((mapCochainComplex j).obj M)) ≅
      totalComplex (curriedTensor (ModuleCat.{u} D)) ((mapCochainComplex g).obj Y)
        ((mapCochainComplex i).obj M) :=
  (extendScalarsMonoidalIso g Y ((mapCochainComplex j).obj M)).symm ≪≫
    ((totalBifunctor (curriedTensor (ModuleCat.{u} D))).obj ((mapCochainComplex g).obj Y)).mapIso
      ((NatIso.mapHomologicalComplex (extendScalarsComp' h) (ComplexShape.up ℤ)).app M)

/-- The diagram chase in the proof of `extendTotalComplexIso_hom_naturality`. -/
private lemma extendTotalComplexIso_hom_naturality_diagram {𝒟 : Type*} [Category* 𝒟]
    {X X' Z Z' W W' : 𝒟} (e : Z ≅ X) (e' : Z' ≅ X') (m : X ⟶ X') (n : Z ⟶ Z') (s : Z ⟶ W)
    (s' : Z' ⟶ W') (q : W ⟶ W') (w₁ : n ≫ e'.hom = e.hom ≫ m) (w₂ : s ≫ q = n ≫ s') :
    m ≫ e'.inv ≫ s' = (e.inv ≫ s) ≫ q := by
  rw [Category.assoc, w₂, Iso.eq_inv_comp, ← reassoc_of% w₁, Iso.hom_inv_id_assoc]

/-- The isomorphism `D ⊗_C (Y ⊗_C (C ⊗_R M)) ≅ (D ⊗_C Y) ⊗_D (D ⊗_R M)` is natural in the complex
`Y` of `C`-modules. -/
lemma extendTotalComplexIso_hom_naturality (h : g.comp j = i)
    {Y Y' : CochainComplex (ModuleCat.{u} C) ℤ} (y : Y ⟶ Y')
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (mapCochainComplex g).map (((totalBifunctor (curriedTensor (ModuleCat.{u} C))).map y).app
          ((mapCochainComplex j).obj M)) ≫ (extendTotalComplexIso h Y' M).hom =
      (extendTotalComplexIso h Y M).hom ≫
        ((totalBifunctor (curriedTensor (ModuleCat.{u} D))).map ((mapCochainComplex g).map y)).app
          ((mapCochainComplex i).obj M) := by
  let L := (mapCochainComplex j).obj M
  let T' := totalBifunctor (curriedTensor (ModuleCat.{u} D))
  have h₁ := extendScalarsMonoidalIso_naturality g y (𝟙 L)
  have hl : ((mapCochainComplex g).map y ⊗ₘ (mapCochainComplex g).map (𝟙 L)) =
      (T'.map ((mapCochainComplex g).map y)).app ((mapCochainComplex g).obj L) := by
    rw [CategoryTheory.Functor.map_id]
    exact MonoidalCategory.tensorHom_id ..
  have hr : (y ⊗ₘ 𝟙 L) = ((totalBifunctor (curriedTensor (ModuleCat.{u} C))).map y).app L := rfl
  rw [hl, hr] at h₁
  have h₂ := (T'.map ((mapCochainComplex g).map y)).naturality
    ((NatIso.mapHomologicalComplex (extendScalarsComp' h) (ComplexShape.up ℤ)).app M).hom
  exact extendTotalComplexIso_hom_naturality_diagram _ _ _ _ _ _ _ h₁ h₂

/-- The isomorphism `extendTotalComplexIso` sends `1 ⊗ (y ⊗ (1 ⊗ m))` to `(1 ⊗ y) ⊗ (1 ⊗ m)`. -/
lemma extendTotalComplexIso_hom_f_mk (h : g.comp j = i) (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (p q n : ℤ) (hn : p + q = n) (y : Y.X p)
    (m : M.X q) :
    (extendTotalComplexIso h Y M).hom.f n (ExtendScalars.mk g 1
        (HomologicalComplex.ιTensorObj Y ((mapCochainComplex j).obj M) p q n hn
          (y ⊗ₜ[C] ExtendScalars.mk j 1 m))) =
      HomologicalComplex.ιTensorObj ((mapCochainComplex g).obj Y) ((mapCochainComplex i).obj M)
        p q n hn (ExtendScalars.mk g 1 y ⊗ₜ[D] ExtendScalars.mk i 1 m) := by
  let Y' := (mapCochainComplex g).obj Y
  let L := (mapCochainComplex j).obj M
  let s := ((NatIso.mapHomologicalComplex (extendScalarsComp' h) (ComplexShape.up ℤ)).app M).hom
  have h₁ := extendScalarsMonoidalIso_inv_f_mk g Y L p q n hn y (ExtendScalars.mk j 1 m)
  have h₂ : HomologicalComplex.ιTensorObj Y' ((mapCochainComplex g).obj L) p q n hn ≫
      (((totalBifunctor (curriedTensor (ModuleCat.{u} D))).obj Y').map s).f n =
        (Y'.X p ◁ s.f q) ≫ HomologicalComplex.ιTensorObj Y' ((mapCochainComplex i).obj M)
          p q n hn := ιTensorObj_comp_map_right_f Y' s p q n hn
  have h₃ := congrArg (fun r ↦ r (ExtendScalars.mk g 1 y ⊗ₜ[D]
    ExtendScalars.mk g 1 (ExtendScalars.mk j 1 m))) h₂
  have h₄ : s.f q (ExtendScalars.mk g 1 (ExtendScalars.mk j 1 m)) = ExtendScalars.mk i 1 m :=
    extendScalarsComp'_hom_app_mk_one h (M.X q) m
  exact (congrArg _ h₁).trans (h₃.trans (congrArg
    (fun l ↦ HomologicalComplex.ιTensorObj Y' ((mapCochainComplex i).obj M) p q n hn
      (ExtendScalars.mk g 1 y ⊗ₜ[D] l)) h₄))

/-- **Associativity.** For a pushout square of commutative rings with sides `f : A → B`,
`a : A → C`, `g : C → D`, `b : B → D` and homomorphisms `R → C → D`, the isomorphism
`B ⊗_A (Y ⊗_R M) ≅ (D ⊗_C Y) ⊗_R M` of complexes of `B`-modules. -/
def extendRestrictTensorIso
    (hsq : IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom f) (CommRingCat.ofHom g)
      (CommRingCat.ofHom b)) (h : g.comp j = i) (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (mapCochainComplex f).obj (restrictTensor a j Y M) ≅
      restrictTensor b i ((mapCochainComplex g).obj Y) M :=
  extendRestrictIso hsq _ ≪≫
    ((restrictScalars.{u, u, u} b).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (extendTotalComplexIso h Y M)

/-- The diagram chase in the proof of `extendRestrictTensorIso_hom_naturality`. -/
private lemma extendRestrictTensorIso_hom_naturality_diagram {𝒞 𝒟 : Type*} [Category* 𝒞]
    [Category* 𝒟] {G : 𝒟 ⥤ 𝒞} {X X' : 𝒞} {Z Z' W W' : 𝒟} (m : X ⟶ X') (e : X ⟶ G.obj Z)
    (e' : X' ⟶ G.obj Z') (n : Z ⟶ Z') (s : Z ⟶ W) (s' : Z' ⟶ W') (q : W ⟶ W')
    (w₁ : m ≫ e' = e ≫ G.map n) (w₂ : n ≫ s' = s ≫ q) :
    m ≫ e' ≫ G.map s' = (e ≫ G.map s) ≫ G.map q := by
  rw [reassoc_of% w₁, Category.assoc, ← G.map_comp, w₂, G.map_comp]

/-- The associativity isomorphism `B ⊗_A (Y ⊗_R M) ≅ (D ⊗_C Y) ⊗_R M` is natural in `Y`. -/
lemma extendRestrictTensorIso_hom_naturality
    (hsq : IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom f) (CommRingCat.ofHom g)
      (CommRingCat.ofHom b)) (h : g.comp j = i) {Y Y' : CochainComplex (ModuleCat.{u} C) ℤ}
    (y : Y ⟶ Y') (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (mapCochainComplex f).map (restrictTensorMap a j y M) ≫
        (extendRestrictTensorIso hsq h Y' M).hom =
      (extendRestrictTensorIso hsq h Y M).hom ≫
        restrictTensorMap b i ((mapCochainComplex g).map y) M := by
  let G := (restrictScalars.{u, u, u} b).mapHomologicalComplex (ComplexShape.up ℤ)
  have h₁ := extendRestrictIso_hom_naturality hsq
    (((totalBifunctor (curriedTensor (ModuleCat.{u} C))).map y).app ((mapCochainComplex j).obj M))
  have h₂ := extendTotalComplexIso_hom_naturality h y M
  exact extendRestrictTensorIso_hom_naturality_diagram _ _ _ _ _ _ _ h₁ h₂

/-- The associativity isomorphism sends `1 ⊗ (y ⊗ m)` to `(1 ⊗ y) ⊗ m`. -/
lemma extendRestrictTensorIso_hom_f_mk
    (hsq : IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom f) (CommRingCat.ofHom g)
      (CommRingCat.ofHom b)) (h : g.comp j = i) (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (p q n : ℤ) (hn : p + q = n) (y : Y.X p)
    (m : M.X q) :
    (extendRestrictTensorIso hsq h Y M).hom.f n
        (ExtendScalars.mk f 1 (restrictTensorMk a j Y M p q n hn y m)) =
      restrictTensorMk b i ((mapCochainComplex g).obj Y) M p q n hn (ExtendScalars.mk g 1 y) m := by
  let T := totalComplex (curriedTensor (ModuleCat.{u} C)) Y ((mapCochainComplex j).obj M)
  let t : T.X n := restrictTensorMk a j Y M p q n hn y m
  have h₁ : (extendRestrictIso hsq T).hom.f n (ExtendScalars.mk f 1 t) =
      ExtendScalars.mk g 1 t :=
    (extendScalarsBaseChangeIso_hom_app_mk a f g b hsq (T.X n) 1 t).trans
      (congrArg (fun r ↦ ExtendScalars.mk g r t) (map_one b))
  exact (congrArg _ h₁).trans (extendTotalComplexIso_hom_f_mk h Y M p q n hn y m)

end CochainComplex.ExtendScalars
