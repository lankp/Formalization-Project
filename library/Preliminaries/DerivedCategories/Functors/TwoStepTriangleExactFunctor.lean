/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowCoreflection
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategorySingleFunctorShift
public import Preliminaries.DerivedCategories.Functors.ExactFunctorChainComplex
public import Preliminaries.DerivedCategories.Functors.TwoStepTriangle
public import Preliminaries.DerivedCategories.TopDegreeBaseChange.TopSingleProjection
public import Preliminaries.DerivedCategories.Triangulated.CommShiftAdd

/-!
# Exact functors and objects with cohomology in degrees `-1` and `0`

Let `F : C₁ ⥤ C₂` be an exact functor between abelian categories, `X` an object of `D(C₂)` and
`Y` an object of `D(C₁)`, both with cohomology only in the degrees `-1` and `0`.  A morphism
`X ⟶ F(Y)` that induces `c` on `H⁰` and `a` on `H⁻¹` gives a morphism from the truncation triangle
of `X` to the image under `F` of the truncation triangle of `Y`; in particular `a[2]` and `c`
commute with the connecting morphisms of `X` and `Y`.  This rests on AxiomMath's comparison
`CategoryTheory.Functor.mapDerivedCategoryHomologyIso` of `Hⁿ(F(Y))` with `F(Hⁿ(Y))`.

## Main results

* `CategoryTheory.Functor.homologyFunctor_map_mapDerivedCategorySingleFunctor_hom_app`: on an
  object in a single degree, the comparison is the canonical one.
* `CategoryTheory.Functor.twoStepConnectingHom_naturality`: the connecting morphisms are
  natural along an exact functor.
-/

@[expose] public section

open CategoryTheory Category Limits Pretriangulated DerivedCategory

open DerivedCategory.TStructure (t)

open DCAG.MapDerivedCategorySingleShift

universe w₁ w₂ v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor preserves the objects of the derived category in degrees `≥ n` (AxiomMath's
`CategoryTheory.Functor.isGE_obj_mapDerivedCategory`). -/
instance instIsGEMapDerivedCategoryObj (Y : DerivedCategory C₁) (n : ℤ) [Y.IsGE n] :
    (F.mapDerivedCategory.obj Y).IsGE n :=
  F.isGE_obj_mapDerivedCategory Y n inferInstance

/-- An exact functor preserves the objects of the derived category in degrees `≤ n` (AxiomMath's
`DCAG.Homology.isLE_mapDerivedCategory_obj`). -/
instance instIsLEMapDerivedCategoryObj (Y : DerivedCategory C₁) (n : ℤ) [Y.IsLE n] :
    (F.mapDerivedCategory.obj Y).IsLE n :=
  DCAG.Homology.isLE_mapDerivedCategory_obj F Y n

/-- For a complex `X[-n]` in a single degree, the class of a cycle is the cycle, under the
identification of `Hⁿ(X[-n])` with `X`. -/
private lemma homologyπ_single_comp_singleObjHomologySelfIso_hom {C : Type*} [Category C]
    [Abelian C] (n : ℤ) (X : C) :
    ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj X).homologyπ n ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n X).hom =
      ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj X).iCycles n ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n X).hom := by
  rw [HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
    HomologicalComplex.singleObjCyclesSelfIso_hom]

omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] in
/-- On a complex `P[-n]` in a single degree, the comparison `Hⁿ(F(P[-n])) ≅ F(Hⁿ(P[-n]))` of an
exact functor on complexes is compatible with the identifications of `Hⁿ(P[-n])` with `P`. -/
lemma homologyMap_singleMapHomologicalComplex_hom_app (n : ℤ) (P : C₁) :
    HomologicalComplex.homologyMap
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app P) n ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n (F.obj P)).hom =
      (DCAG.DerivedIndexing.mapExactHomologyIso F
          ((HomologicalComplex.single C₁ (ComplexShape.up ℤ) n).obj P) n).hom ≫
        F.map (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n P).hom := by
  let K := (HomologicalComplex.single C₁ (ComplexShape.up ℤ) n).obj P
  let s := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app P
  have hs : s.f n = F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n P).hom ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n (F.obj P)).inv :=
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self F (ComplexShape.up ℤ) n P
  have L : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ n ≫
      HomologicalComplex.homologyMap s n ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n (F.obj P)).hom =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).iCycles n ≫
        F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n P).hom := by
    refine (HomologicalComplex.homologyπ_naturality_assoc s n _).trans
      ((congrArg (_ ≫ ·) (homologyπ_single_comp_singleObjHomologySelfIso_hom n (F.obj P))).trans
        ((HomologicalComplex.cyclesMap_i_assoc s n _).trans (congrArg (_ ≫ ·) ?_)))
    rw [hs, assoc, Iso.inv_hom_id, comp_id]
  have R : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ n ≫
      (DCAG.DerivedIndexing.mapExactHomologyIso F K n).hom ≫
        F.map (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n P).hom =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).iCycles n ≫
        F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n P).hom := by
    rw [DCAG.DerivedIndexing.homologyπ_mapExactHomologyIso_hom_assoc, ← F.map_comp,
      homologyπ_single_comp_singleObjHomologySelfIso_hom, F.map_comp,
      DCAG.DerivedIndexing.mapExactCyclesIso_hom_iCycles_assoc]
  exact (cancel_epi (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ n)).1
    (L.trans R.symm)

/-- The diagram chase in the proof of
`homologyFunctor_map_mapDerivedCategorySingleFunctor_hom_app`. -/
private lemma homology_single_diagram {𝒟 : Type*} [Category* 𝒟] {A A' B D E G T : 𝒟} (i : A ⟶ A')
    [IsIso i] (k : A' ⟶ B) (q : A ⟶ B) (f₂ : B ⟶ D) (g : A ⟶ E) (r : E ⟶ D) (s₂ : D ⟶ T) (m : E ⟶ G)
    (s₁ : G ⟶ T) (w : A' ⟶ G) (e₁ : i ≫ k = q) (e₂ : q ≫ f₂ = g ≫ r) (e₃ : r ≫ s₂ = m ≫ s₁)
    (e₄ : i ≫ w = g ≫ m) : k ≫ f₂ ≫ s₂ = w ≫ s₁ := by
  rw [← cancel_epi i, reassoc_of% e₁, reassoc_of% e₂, e₃, reassoc_of% e₄]

/-- On an object `P[-n]` of the derived category, the comparison of `Hⁿ(F(P[-n]))` with
`F(Hⁿ(P[-n]))` is compatible with `F(P[-n]) ≅ F(P)[-n]` and the identifications of
`Hⁿ(P[-n])` with `P`. -/
lemma homologyFunctor_map_mapDerivedCategorySingleFunctor_hom_app (n : ℤ) (P : C₁) :
    (homologyFunctor C₂ n).map ((F.mapDerivedCategorySingleFunctor n).hom.app P) ≫
        (singleFunctorCompHomologyFunctorIso C₂ n).hom.app (F.obj P) =
      (F.mapDerivedCategoryHomologyIso n).hom.app ((singleFunctor C₁ n).obj P) ≫
        F.map ((singleFunctorCompHomologyFunctorIso C₁ n).hom.app P) := by
  let K := (HomologicalComplex.single C₁ (ComplexShape.up ℤ) n).obj P
  let s := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app P
  have h₁ := map_mapDerivedCategoryFactors_inv_app_comp_mapDerivedCategoryHomologyIso_hom_app
    F n K
  have h₂ := homologyFunctorFactors_hom_naturality s n
  have h₃ := homologyMap_singleMapHomologicalComplex_hom_app F n P
  have hκ : F.mapDerivedCategoryFactors.inv.app K ≫
      (F.mapDerivedCategorySingleFunctor n).hom.app P = Q.map s := by
    have e : (F.mapDerivedCategorySingleFunctor n).hom.app P =
        𝟙 _ ≫ F.mapDerivedCategoryFactors.hom.app K ≫ Q.map s := by
      simp [s, K, Functor.mapDerivedCategorySingleFunctor, singleFunctorIsoCompQ,
        CochainComplex.singleFunctor]
    exact (congrArg (F.mapDerivedCategoryFactors.inv.app K ≫ ·) (e.trans (id_comp _))).trans
      (F.mapDerivedCategoryFactors.inv_hom_id_app_assoc K _)
  have hκ' := ((homologyFunctor C₂ n).map_comp _ _).symm.trans
    (congrArg (homologyFunctor C₂ n).map hκ)
  have key := homology_single_diagram
    ((homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.inv.app K)) _ _ _ _ _ _ _ _ _
    hκ' h₂ h₃ h₁
  rw [DCAG.TopSingleProjection.singleFunctorCompHomologyFunctorIso_hom_app,
    DCAG.TopSingleProjection.singleFunctorCompHomologyFunctorIso_hom_app]
  exact key.trans ((assoc _ _ _).trans (congrArg (_ ≫ ·) (F.map_comp _ _).symm))

/-- A morphism `X ⟶ F(Y)`, for `X` in degrees `≤ n` and `Y` in degrees `≥ n`, is determined by
the map `Hⁿ(X) ⟶ F(Hⁿ(Y))` it induces. -/
lemma hom_ext_of_homologyFunctor_map_mapDerivedCategory {X : DerivedCategory C₂} (n : ℤ)
    [X.IsLE n] {Y : DerivedCategory C₁} [Y.IsGE n] {f g : X ⟶ F.mapDerivedCategory.obj Y}
    {B : C₁} (φ : (homologyFunctor C₁ n).obj Y ≅ B)
    (h : (homologyFunctor C₂ n).map f ≫ (F.mapDerivedCategoryHomologyIso n).hom.app Y ≫
        F.map φ.hom =
      (homologyFunctor C₂ n).map g ≫ (F.mapDerivedCategoryHomologyIso n).hom.app Y ≫
        F.map φ.hom) : f = g :=
  hom_ext_of_homologyFunctor_map n ((cancel_mono _).1 h)

section Naturality

/-- The morphism `A[-n] ⟶ F(B[-n])` of the derived category, between objects placed in degree `n`,
induced by a morphism `c : A ⟶ F(B)`. -/
def singleToMapSingle {A : C₂} {B : C₁} (c : A ⟶ F.obj B) (n : ℤ) :
    (singleFunctor C₂ n).obj A ⟶ F.mapDerivedCategory.obj ((singleFunctor C₁ n).obj B) :=
  (singleFunctor C₂ n).map c ≫ (F.mapDerivedCategorySingleFunctor n).inv.app B

/-- The morphism `A[-n] ⟶ F(B[-n])` of `c` is `c[-n]` followed by the isomorphism
`F(B)[-n] ≅ F(B[-n])`. -/
lemma singleToMapSingle_eq {A : C₂} {B : C₁} (c : A ⟶ F.obj B) (n : ℤ) :
    F.singleToMapSingle c n =
      (singleFunctor C₂ n).map c ≫ (F.mapDerivedCategorySingleFunctor n).inv.app B :=
  rfl

/-- The morphism `A[-n] ⟶ F(B[-n])` of `c : A ⟶ F(B)` induces `c` on `Hⁿ`. -/
lemma homologyFunctor_map_singleToMapSingle {A : C₂} {B : C₁} (c : A ⟶ F.obj B) (n : ℤ) :
    (homologyFunctor C₂ n).map (F.singleToMapSingle c n) ≫
        (F.mapDerivedCategoryHomologyIso n).hom.app ((singleFunctor C₁ n).obj B) ≫
          F.map ((singleFunctorCompHomologyFunctorIso C₁ n).hom.app B) =
      (singleFunctorCompHomologyFunctorIso C₂ n).hom.app A ≫ c := by
  rw [← F.homologyFunctor_map_mapDerivedCategorySingleFunctor_hom_app n B,
    ← Functor.map_comp_assoc, singleToMapSingle, assoc]
  have e : (F.mapDerivedCategorySingleFunctor n).inv.app B ≫
      (F.mapDerivedCategorySingleFunctor n).hom.app B = 𝟙 _ := Iso.inv_hom_id_app _ _
  exact (congrArg (fun w ↦ (homologyFunctor C₂ n).map ((singleFunctor C₂ n).map c ≫ w) ≫
    (singleFunctorCompHomologyFunctorIso C₂ n).hom.app (F.obj B)) e).trans
      ((congrArg (fun w ↦ (homologyFunctor C₂ n).map w ≫
        (singleFunctorCompHomologyFunctorIso C₂ n).hom.app (F.obj B)) (comp_id _)).trans
        ((singleFunctorCompHomologyFunctorIso C₂ n).hom.naturality c))

/-- The morphism `A[1] ⟶ F(B[1])` of a morphism `a : A ⟶ F(B)`. -/
def shiftSingleToMap {A : C₂} {B : C₁} (a : A ⟶ F.obj B) :
    ((singleFunctor C₂ 0).obj A)⟦(1 : ℤ)⟧ ⟶
      F.mapDerivedCategory.obj (((singleFunctor C₁ 0).obj B)⟦(1 : ℤ)⟧) :=
  (F.singleToMapSingle a 0)⟦(1 : ℤ)⟧' ≫ (F.mapDerivedCategory.commShiftIso (1 : ℤ)).inv.app _

/-- The diagram chase in the proof of `shiftSingleToMap_comp_map_shiftSingleIso_hom`. -/
private lemma shiftSingleToMap_diagram {𝒟 : Type*} [Category* 𝒟] {U V V' W Z W' : 𝒟} (x : U ⟶ V)
    (y : V ⟶ V') (z : V' ⟶ W) (o : W ⟶ Z) (p : V ⟶ W') (q : W' ⟶ Z) (r : U ⟶ W')
    (e₁ : y ≫ z ≫ o = p ≫ q) (e₂ : x ≫ p = r) : ((x ≫ y) ≫ z) ≫ o = r ≫ q := by
  rw [assoc, assoc, e₁, reassoc_of% e₂]

private lemma singleToMapSingle_comp_hom_app {A : C₂} {B : C₁} (a : A ⟶ F.obj B) (n : ℤ) :
    F.singleToMapSingle a n ≫ (F.mapDerivedCategorySingleFunctor n).hom.app B =
      (singleFunctor C₂ n).map a :=
  (assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Iso.inv_hom_id_app (F.mapDerivedCategorySingleFunctor n) B)).trans (comp_id _))

/-- The morphism `A[1] ⟶ F(B[1])` of `a`, read in degree `-1`. -/
lemma shiftSingleToMap_comp_map_shiftSingleIso_hom {A : C₂} {B : C₁} (a : A ⟶ F.obj B) :
    F.shiftSingleToMap a ≫ F.mapDerivedCategory.map (shiftSingleIso B).hom =
      (shiftSingleIso A).hom ≫ F.singleToMapSingle a (-1) := by
  have h : (F.mapDerivedCategory.commShiftIso (1 : ℤ)).inv.app ((singleFunctor C₁ 0).obj B) ≫
      F.mapDerivedCategory.map (shiftSingleIso B).hom ≫
        (F.mapDerivedCategorySingleFunctor (-1)).hom.app B =
      ((F.mapDerivedCategorySingleFunctor 0).hom.app B)⟦(1 : ℤ)⟧' ≫
        (shiftSingleIso (F.obj B)).hom := by
    have hc := congrArg (fun s ↦ NatTrans.app s B)
      ((mapDerivedCategorySingleFunctorsIso F).hom.comm 1 (-1) 0 (by lia))
    simp only [NatTrans.comp_app, SingleFunctors.postcomp_shiftIso_hom_app,
      Functor.whiskerRight_app, precomp_shiftIso_hom_app,
      mapDerivedCategorySingleFunctorsIso_hom_hom_app] at hc
    exact (assoc _ _ _).symm.trans hc
  have nat : ((singleFunctor C₂ 0).map a)⟦(1 : ℤ)⟧' ≫ (shiftSingleIso (F.obj B)).hom =
      (shiftSingleIso A).hom ≫ (singleFunctor C₂ (-1)).map a :=
    ((singleFunctors C₂).shiftIso 1 (-1) 0 (by lia)).hom.naturality a
  have v : (F.singleToMapSingle a 0)⟦(1 : ℤ)⟧' ≫
      ((F.mapDerivedCategorySingleFunctor 0).hom.app B)⟦(1 : ℤ)⟧' =
        ((singleFunctor C₂ 0).map a)⟦(1 : ℤ)⟧' :=
    (Functor.map_comp _ _ _).symm.trans (congrArg _ (F.singleToMapSingle_comp_hom_app a 0))
  refine (cancel_mono ((F.mapDerivedCategorySingleFunctor (-1)).hom.app B)).1 ?_
  exact (shiftSingleToMap_diagram _ _ _ _ _ _ _ h v).trans
    (nat.trans ((congrArg (_ ≫ ·) (F.singleToMapSingle_comp_hom_app a (-1)).symm).trans
      (assoc _ _ _).symm))

/-- The morphism `A[1] ⟶ F(B[1])` of `a : A ⟶ F(B)` induces `a` on `H⁻¹`. -/
lemma homologyFunctor_map_shiftSingleToMap {A : C₂} {B : C₁} (a : A ⟶ F.obj B) :
    (homologyFunctor C₂ (-1)).map (F.shiftSingleToMap a) ≫
        (F.mapDerivedCategoryHomologyIso (-1)).hom.app _ ≫ F.map (homologyShiftSingleIso B).hom =
      (homologyShiftSingleIso A).hom ≫ a := by
  have nat := (F.mapDerivedCategoryHomologyIso (-1)).hom.naturality (shiftSingleIso B).hom
  have h := congrArg (homologyFunctor C₂ (-1)).map
    (F.shiftSingleToMap_comp_map_shiftSingleIso_hom a)
  rw [Functor.map_comp, Functor.map_comp] at h
  have s := F.homologyFunctor_map_singleToMapSingle a (-1)
  rw [homologyShiftSingleIso_hom, homologyShiftSingleIso_hom, F.map_comp, assoc, ← s,
    ← reassoc_of% h]
  exact congrArg (_ ≫ ·) ((assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) nat.symm).trans (assoc _ _ _)))

/-- The shift of the morphism `A[1] ⟶ F(B[1])` of `a`, followed by the comparison of `F(B[1])`
with `F(B)[1]`, is the double shift of the morphism `A ⟶ F(B)`. -/
lemma shiftSingleToMap_shift_comp_commShiftIso_hom_app {A : C₂} {B : C₁} (a : A ⟶ F.obj B) :
    (F.shiftSingleToMap a)⟦(1 : ℤ)⟧' ≫ ((F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app
        ((singleFunctor C₁ 0).obj B))⟦(1 : ℤ)⟧' =
      (F.singleToMapSingle a 0)⟦(1 : ℤ)⟧'⟦(1 : ℤ)⟧' :=
  (Functor.map_comp _ _ _).symm.trans (congrArg _ ((assoc _ _ _).trans
    ((congrArg ((F.singleToMapSingle a 0)⟦(1 : ℤ)⟧' ≫ ·)
      ((F.mapDerivedCategory.commShiftIso (1 : ℤ)).inv_hom_id_app _)).trans (comp_id _))))

variable {X : DerivedCategory C₂} [X.IsLE 0] [X.IsGE (-1)] {A₀ A₁ : C₂}
  (h₀ : (homologyFunctor C₂ 0).obj X ≅ A₀) (h₁ : (homologyFunctor C₂ (-1)).obj X ≅ A₁)
  {Y : DerivedCategory C₁} [Y.IsLE 0] [Y.IsGE (-1)] {B₀ B₁ : C₁}
  (k₀ : (homologyFunctor C₁ 0).obj Y ≅ B₀) (k₁ : (homologyFunctor C₁ (-1)).obj Y ≅ B₁)
  (m : X ⟶ F.mapDerivedCategory.obj Y) (c : A₀ ⟶ F.obj B₀) (a : A₁ ⟶ F.obj B₁)

/-- A morphism `m : X ⟶ F(Y)` inducing `a` on `H⁻¹` commutes with the first morphisms of the
truncation triangles. -/
lemma shiftSingleToMap_comp_map_twoStepTriangle_mor₁
    (hm₁ : (homologyFunctor C₂ (-1)).map m ≫ (F.mapDerivedCategoryHomologyIso (-1)).hom.app Y ≫
      F.map k₁.hom = h₁.hom ≫ a) :
    F.shiftSingleToMap a ≫ F.mapDerivedCategory.map (twoStepTriangle Y k₀ k₁).mor₁ =
      (twoStepTriangle X h₀ h₁).mor₁ ≫ m := by
  have hT := F.mapDerivedCategory.map_distinguished _ (twoStepTriangle_distinguished Y k₀ k₁)
  let μ : ((singleFunctor C₂ 0).obj A₁)⟦(1 : ℤ)⟧ ⟶ X := (twoStepTriangle X h₀ h₁).mor₁
  let ν : ((singleFunctor C₁ 0).obj B₁)⟦(1 : ℤ)⟧ ⟶ Y := (twoStepTriangle Y k₀ k₁).mor₁
  have hμ : (homologyFunctor C₂ (-1)).map μ ≫ h₁.hom = (homologyShiftSingleIso A₁).hom :=
    homologyFunctor_map_twoStepTriangle_mor₁ X h₀ h₁
  have hν : (homologyFunctor C₁ (-1)).map ν ≫ k₁.hom = (homologyShiftSingleIso B₁).hom :=
    homologyFunctor_map_twoStepTriangle_mor₁ Y k₀ k₁
  obtain ⟨a', ha'⟩ : ∃ a' : ((singleFunctor C₂ 0).obj A₁)⟦(1 : ℤ)⟧ ⟶
      F.mapDerivedCategory.obj (((singleFunctor C₁ 0).obj B₁)⟦(1 : ℤ)⟧),
        μ ≫ m = a' ≫ F.mapDerivedCategory.map ν :=
    Triangle.coyoneda_exact₂ _ hT (μ ≫ m)
      (t.zero (X := ((singleFunctor C₂ 0).obj A₁)⟦(1 : ℤ)⟧)
        (Y := F.mapDerivedCategory.obj ((singleFunctor C₁ 0).obj B₀)) _ (-1) 0 (by lia))
  have nat := (F.mapDerivedCategoryHomologyIso (-1)).hom.naturality ν
  have h := congrArg (homologyFunctor C₂ (-1)).map ha'
  rw [Functor.map_comp, Functor.map_comp] at h
  have e : a' = F.shiftSingleToMap a := by
    refine F.hom_ext_of_homologyFunctor_map_mapDerivedCategory (-1) (homologyShiftSingleIso B₁)
      (Eq.trans ?_ (F.homologyFunctor_map_shiftSingleToMap a).symm)
    rw [← hν, F.map_comp, ← hμ, assoc, ← hm₁, reassoc_of% h]
    exact congrArg (_ ≫ ·) ((assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) nat.symm).trans (assoc _ _ _)))
  rw [← e]
  exact ha'.symm

/-- If `m : X ⟶ F(Y)` induces `c` on `H⁰`, then the morphism `A₀[0] ⟶ F(B₀[0])` that commutes with
`m` and the second morphisms of the truncation triangles is the one of `c`. -/
lemma eq_singleToMapSingle_of_twoStepTriangle_mor₂_comp
    (hm₀ : (homologyFunctor C₂ 0).map m ≫ (F.mapDerivedCategoryHomologyIso 0).hom.app Y ≫
      F.map k₀.hom = h₀.hom ≫ c)
    {c' : (singleFunctor C₂ 0).obj A₀ ⟶ F.mapDerivedCategory.obj ((singleFunctor C₁ 0).obj B₀)}
    (hc : (twoStepTriangle X h₀ h₁).mor₂ ≫ c' =
      m ≫ F.mapDerivedCategory.map (twoStepTriangle Y k₀ k₁).mor₂) :
    c' = F.singleToMapSingle c 0 := by
  let σ := (singleFunctorCompHomologyFunctorIso C₁ 0).app B₀
  let μ : X ⟶ (singleFunctor C₂ 0).obj A₀ := (twoStepTriangle X h₀ h₁).mor₂
  let ν : Y ⟶ (singleFunctor C₁ 0).obj B₀ := (twoStepTriangle Y k₀ k₁).mor₂
  have hμ : (homologyFunctor C₂ 0).map μ ≫
      ((singleFunctorCompHomologyFunctorIso C₂ 0).app A₀).hom = h₀.hom :=
    homologyFunctor_map_twoStepTriangle_mor₂ X h₀ h₁
  have hν : (homologyFunctor C₁ 0).map ν ≫ σ.hom = k₀.hom :=
    homologyFunctor_map_twoStepTriangle_mor₂ Y k₀ k₁
  have : IsIso ((homologyFunctor C₂ 0).map μ) := by
    rw [← Iso.eq_comp_inv] at hμ
    rw [hμ]
    infer_instance
  have nat := (F.mapDerivedCategoryHomologyIso 0).hom.naturality ν
  have h : (homologyFunctor C₂ 0).map μ ≫ (homologyFunctor C₂ 0).map c' =
      (homologyFunctor C₂ 0).map m ≫ (homologyFunctor C₂ 0).map (F.mapDerivedCategory.map ν) :=
    ((homologyFunctor C₂ 0).map_comp _ _).symm.trans
      ((congrArg (homologyFunctor C₂ 0).map hc).trans ((homologyFunctor C₂ 0).map_comp _ _))
  refine F.hom_ext_of_homologyFunctor_map_mapDerivedCategory 0 σ
    (Eq.trans ?_ (F.homologyFunctor_map_singleToMapSingle c 0).symm)
  rw [← cancel_epi ((homologyFunctor C₂ 0).map μ), reassoc_of% h]
  refine Eq.trans ?_ ((hm₀.trans (congrArg (· ≫ c) hμ.symm)).trans (assoc _ _ _))
  rw [← hν, F.map_comp]
  exact congrArg (_ ≫ ·) ((assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) nat).trans (assoc _ _ _)))

/-- The diagram chase in the proof of `twoStepConnectingHom_naturality`. -/
private lemma twoStepConnectingHom_naturality_diagram {𝒟 : Type*} [Category* 𝒟]
    {S T T' U V V' W K K' : 𝒟} (d : S ⟶ T) (i : T ⟶ U) (s₂ : U ⟶ W) (s₁₁ : T ⟶ V') (i' : V' ⟶ W)
    (x : T ⟶ V) (y : V ⟶ V') (c₀ : S ⟶ T') (d' : T' ⟶ K) (z : K ⟶ V) (u : K ⟶ K') (s : K' ⟶ W)
    (e₁ : i ≫ s₂ = s₁₁ ≫ i') (e₂ : x ≫ y = s₁₁) (e₃ : d ≫ x = c₀ ≫ d' ≫ z)
    (e₄ : u ≫ s = z ≫ y ≫ i') : (d ≫ i) ≫ s₂ = c₀ ≫ (d' ≫ u) ≫ s := by
  rw [assoc, e₁, ← e₂, assoc, reassoc_of% e₃, assoc, e₄]

/-- The connecting morphisms of objects with cohomology only in the degrees `-1` and `0` are
natural along an exact functor `F`: if `m : X ⟶ F(Y)` induces `c` on `H⁰` and `a` on `H⁻¹`, then
`a[2]` and `c` commute with the connecting morphisms of `X` and `Y`. -/
theorem twoStepConnectingHom_naturality
    (hm₀ : (homologyFunctor C₂ 0).map m ≫ (F.mapDerivedCategoryHomologyIso 0).hom.app Y ≫
      F.map k₀.hom = h₀.hom ≫ c)
    (hm₁ : (homologyFunctor C₂ (-1)).map m ≫ (F.mapDerivedCategoryHomologyIso (-1)).hom.app Y ≫
      F.map k₁.hom = h₁.hom ≫ a) :
    twoStepConnectingHom X h₀ h₁ ≫ (F.singleToMapSingle a 0)⟦(2 : ℤ)⟧' =
      F.singleToMapSingle c 0 ≫ F.mapDerivedCategory.map (twoStepConnectingHom Y k₀ k₁) ≫
        (F.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ := by
  obtain ⟨c', hc₂, hc₃⟩ : ∃ c' : (singleFunctor C₂ 0).obj A₀ ⟶
      F.mapDerivedCategory.obj ((singleFunctor C₁ 0).obj B₀),
        (twoStepTriangle X h₀ h₁).mor₂ ≫ c' =
          m ≫ F.mapDerivedCategory.map (twoStepTriangle Y k₀ k₁).mor₂ ∧
        (twoStepTriangle X h₀ h₁).mor₃ ≫ (F.shiftSingleToMap a)⟦(1 : ℤ)⟧' =
          c' ≫ F.mapDerivedCategory.map (twoStepTriangle Y k₀ k₁).mor₃ ≫
            (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app _ :=
    complete_distinguished_triangle_morphism _ _ (twoStepTriangle_distinguished X h₀ h₁)
      (F.mapDerivedCategory.map_distinguished _ (twoStepTriangle_distinguished Y k₀ k₁))
      (F.shiftSingleToMap a) m
      (F.shiftSingleToMap_comp_map_twoStepTriangle_mor₁ h₀ h₁ k₀ k₁ m a hm₁).symm
  have e : c' = F.singleToMapSingle c 0 :=
    F.eq_singleToMapSingle_of_twoStepTriangle_mor₂_comp h₀ h₁ k₀ k₁ m c hm₀ hc₂
  subst e
  let D := F.mapDerivedCategory
  have hs := D.map_shiftFunctorAdd'_inv_app_comp_commShiftIso_hom_app (1 : ℤ) 1 2 (by lia)
    ((singleFunctor C₁ 0).obj B₁)
  have ha := F.shiftSingleToMap_shift_comp_commShiftIso_hom_app a
  have nat := (shiftFunctorAdd' (DerivedCategory C₂) (1 : ℤ) 1 2 (by lia)).inv.naturality
    (F.singleToMapSingle a 0)
  exact (twoStepConnectingHom_naturality_diagram _ _ _ _ _ _ _ _ _ _ _ _ nat.symm ha hc₃ hs).trans
    (congrArg (fun w ↦ F.singleToMapSingle c 0 ≫ w ≫ _) (D.map_comp _ _).symm)

end Naturality

end CategoryTheory.Functor
