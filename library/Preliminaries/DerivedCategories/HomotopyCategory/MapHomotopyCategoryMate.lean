/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategory/MapHomotopyCategoryMate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.Categories.Localization.MapHomotopyCategoryAdjunctionCounit
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.AlongAnIsomorphism
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology

/-!
# Mates on homotopy categories

Adjunctions of additive functors and squares between them induce adjunctions and squares on homotopy
categories. On a complex, the inverse mate of the induced square is the inverse mate of the given
square in each degree.

## Main results

* `CategoryTheory.Adjunction.mateEquiv_symm_mapHomotopyCategoryCompIso_app_quotient`: the statement
  on complexes.
* `CategoryTheory.Adjunction.isIso_mateEquiv_symm_mapHomotopyCategory_app`: if the inverse mate of a
  square is an isomorphism, so is that of the induced square.
-/

@[expose] public section

open CategoryTheory Category Functor

namespace CategoryTheory

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace Adjunction

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B]

/-- The unit of an adjunction transported along an isomorphism of right adjoints. -/
private lemma ofNatIsoRight_unit_app {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {G H : D ⥤ C} (adj : F ⊣ G) (e : G ≅ H) (X : C) :
    (adj.ofNatIsoRight e).unit.app X = adj.unit.app X ≫ e.hom.app (F.obj X) := by
  rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_id]

/-- The adjunction on homotopy categories that `adj : E ⊣ R` induces, transported along an
isomorphism `P ≅ R`, is induced by the transported adjunction. -/
theorem mapHomotopyCategoryAdjunction_ofNatIsoRight {E : B ⥤ A} {R P : A ⥤ B} [E.Additive]
    [R.Additive] [P.Additive] (adj : E ⊣ R) (ι : P ≅ R) (c : ComplexShape ℤ) :
    (mapHomotopyCategoryAdjunction adj c).ofNatIsoRight
        (DCAG.Homology.mapHomotopyCategoryIso ι c).symm =
      mapHomotopyCategoryAdjunction (adj.ofNatIsoRight ι.symm) c := by
  apply Adjunction.ext
  apply Quotient.natTrans_ext
  ext K
  refine (ofNatIsoRight_unit_app ..).trans
    (((HomotopyCategory.quotient B c).map_comp _ _).symm.trans
      (congrArg (HomotopyCategory.quotient B c).map ?_))
  ext n
  exact (ofNatIsoRight_unit_app adj ι.symm (K.X n)).symm

variable {CZ : Type u₁} [Category.{v₁} CZ] [Preadditive CZ]
  {CU : Type u₂} [Category.{v₂} CU] [Preadditive CU]
  {CT : Type u₃} [Category.{v₃} CT] [Preadditive CT]
  {CT' : Type u₄} [Category.{v₄} CT'] [Preadditive CT']

/-- The inverse mate of the square on homotopy categories that `c₁` and `c₂` induce is, at a complex
`K`, the inverse mate of the given square in each degree. -/
theorem mateEquiv_symm_mapHomotopyCategoryCompIso_app_quotient {ι : Type*} (c : ComplexShape ι)
    {E : CU ⥤ CZ} {P : CZ ⥤ CU} {E' : CT' ⥤ CT} {P' : CT ⥤ CT'} {Pt : CZ ⥤ CT}
    {Pt' : CU ⥤ CT'} {Pa : CZ ⥤ CT'} [E.Additive] [P.Additive] [E'.Additive] [P'.Additive]
    [Pt.Additive] [Pt'.Additive] [Pa.Additive] (adj : E ⊣ P) (adj' : E' ⊣ P')
    (c₁ : P ⋙ Pt' ≅ Pa) (c₂ : Pt ⋙ P' ≅ Pa) (K : HomologicalComplex CU c) :
    ((mateEquiv (mapHomotopyCategoryAdjunction adj c) (mapHomotopyCategoryAdjunction adj' c)).symm
        (TwoSquare.mk _ _ _ _ ((Functor.mapHomotopyCategoryCompIso c₁ c).hom ≫
          (Functor.mapHomotopyCategoryCompIso c₂ c).inv))).app
        ((HomotopyCategory.quotient CU c).obj K) =
      (HomotopyCategory.quotient CT c).map ((NatTrans.mapHomologicalComplex
        ((mateEquiv adj adj').symm
          (TwoSquare.mk _ _ _ _ (c₁.hom ≫ c₂.inv))) c).app K) := by
  simp only [mateEquiv, Equiv.coe_fn_symm_mk, NatTrans.comp_app,
    Functor.leftUnitor_inv_app, Functor.whiskerRight_app, Functor.associator_inv_app,
    Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    Functor.comp_obj, Functor.comp_map, Functor.map_id, Category.id_comp]
  change (HomotopyCategory.quotient CT c).map
      ((E'.mapHomologicalComplex c).map ((Pt'.mapHomologicalComplex c).map
          ((mapHomologicalComplexAdjunction adj c).unit.app K)) ≫
        (E'.mapHomologicalComplex c).map
          ((NatIso.mapHomologicalComplex c₁ c).hom.app ((E.mapHomologicalComplex c).obj K) ≫
            (NatIso.mapHomologicalComplex c₂ c).inv.app ((E.mapHomologicalComplex c).obj K)) ≫
        (mapHomologicalComplexAdjunction adj' c).counit.app
          ((Pt.mapHomologicalComplex c).obj ((E.mapHomologicalComplex c).obj K)) ≫ 𝟙 _) = _
  refine congrArg (HomotopyCategory.quotient CT c).map ?_
  ext n
  simp [mapHomologicalComplexAdjunction]

/-- If the inverse mate of the square given by `c₁` and `c₂` is an isomorphism, so is that of the
square that these induce on homotopy categories. -/
theorem isIso_mateEquiv_symm_mapHomotopyCategory_app {ι : Type*} (c : ComplexShape ι)
    {E : CU ⥤ CZ} {P : CZ ⥤ CU} {E' : CT' ⥤ CT} {P' : CT ⥤ CT'} {Pt : CZ ⥤ CT}
    {Pt' : CU ⥤ CT'} {Pa : CZ ⥤ CT'} [E.Additive] [P.Additive] [E'.Additive] [P'.Additive]
    [Pt.Additive] [Pt'.Additive] [Pa.Additive] (adj : E ⊣ P) (adj' : E' ⊣ P')
    (c₁ : P ⋙ Pt' ≅ Pa) (c₂ : Pt ⋙ P' ≅ Pa)
    [IsIso ((mateEquiv adj adj').symm (TwoSquare.mk _ _ _ _ (c₁.hom ≫ c₂.inv)))]
    (X : HomotopyCategory CU c) :
    IsIso (((mateEquiv (mapHomotopyCategoryAdjunction adj c)
      (mapHomotopyCategoryAdjunction adj' c)).symm
        (TwoSquare.mk _ _ _ _ ((Functor.mapHomotopyCategoryCompIso c₁ c).hom ≫
          (Functor.mapHomotopyCategoryCompIso c₂ c).inv))).app X) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  rw [mateEquiv_symm_mapHomotopyCategoryCompIso_app_quotient]
  have (n : ι) : IsIso (((NatTrans.mapHomologicalComplex ((mateEquiv adj adj').symm
      (TwoSquare.mk _ _ _ _ (c₁.hom ≫ c₂.inv))) c).app K).f n) :=
    NatIso.isIso_app_of_isIso ((mateEquiv adj adj').symm _) (K.X n)
  have := HomologicalComplex.Hom.isIso_of_components ((NatTrans.mapHomologicalComplex
    ((mateEquiv adj adj').symm (TwoSquare.mk _ _ _ _ (c₁.hom ≫ c₂.inv))) c).app K)
  exact Functor.map_isIso _ _

/-- The statement of `isIso_mateEquiv_symm_mapHomotopyCategory_app` for adjunctions and squares on
homotopy categories that are equal to induced ones. The right adjoints are given up to isomorphisms
`ιu` and `ιu'`, and the isomorphisms of the square as composites, one of them with the
identification `Pa = Pb`. -/
theorem isIso_mateEquiv_symm_app_of_eq_mapHomotopyCategory {CZ : Type u₁} {CU : Type u₂}
    {CT : Type u₃} {CT' : Type u₄} {_ : Category.{v₁} CZ} {_ : Category.{v₂} CU}
    {_ : Category.{v₃} CT} {_ : Category.{v₄} CT'} {_ : Preadditive CZ} {_ : Preadditive CU}
    {_ : Preadditive CT} {_ : Preadditive CT'} {E : CU ⥤ CZ} {R P : CZ ⥤ CU}
    {E' : CT' ⥤ CT} {R' P' : CT ⥤ CT'} {Pt : CZ ⥤ CT} {Pt' : CU ⥤ CT'} {Pc₁ Pc₂ Pa Pb : CZ ⥤ CT'}
    {_ : E.Additive} {_ : R.Additive} {_ : P.Additive} {_ : E'.Additive} {_ : R'.Additive}
    {_ : P'.Additive} {_ : Pt.Additive} {_ : Pt'.Additive} {_ : Pc₁.Additive} {_ : Pc₂.Additive}
    {_ : Pa.Additive} {_ : Pb.Additive}
    (adj : E ⊣ R) (adj' : E' ⊣ R') (ιu : P ≅ R) (ιu' : P' ≅ R') (c₁ : P ⋙ Pt' ≅ Pc₁)
    (τ₁ : Pc₁ ≅ Pa) (e : Pa = Pb) (c₂ : Pt ⋙ P' ≅ Pc₂) (τ₂ : Pc₂ ≅ Pb) (c : ComplexShape ℤ)
    (eh : Pa.mapHomotopyCategory c = Pb.mapHomotopyCategory c)
    (eh' : Pb.mapHomotopyCategory c = Pb.mapHomotopyCategory c)
    (hadj : E.mapHomotopyCategory c ⊣ P.mapHomotopyCategory c)
    (hadj' : E'.mapHomotopyCategory c ⊣ P'.mapHomotopyCategory c)
    (hhadj : hadj = (mapHomotopyCategoryAdjunction adj c).ofNatIsoRight
      (DCAG.Homology.mapHomotopyCategoryIso ιu c).symm)
    (hhadj' : hadj' = (mapHomotopyCategoryAdjunction adj' c).ofNatIsoRight
      (DCAG.Homology.mapHomotopyCategoryIso ιu' c).symm)
    (F₁ : P.mapHomotopyCategory c ⋙ Pt'.mapHomotopyCategory c ≅ Pb.mapHomotopyCategory c)
    (F₂ : Pt.mapHomotopyCategory c ⋙ P'.mapHomotopyCategory c ≅ Pb.mapHomotopyCategory c)
    (hF₁ : F₁ = Functor.mapHomotopyCategoryCompIso c₁ c ≪≫
      DCAG.Homology.mapHomotopyCategoryIso τ₁ c ≪≫ eqToIso eh)
    (hF₂ : F₂ = Functor.mapHomotopyCategoryCompIso c₂ c ≪≫
      DCAG.Homology.mapHomotopyCategoryIso τ₂ c ≪≫ eqToIso eh')
    (hβ : IsIso ((mateEquiv (adj.ofNatIsoRight ιu.symm) (adj'.ofNatIsoRight ιu'.symm)).symm
      (TwoSquare.mk _ _ _ _ ((c₁ ≪≫ τ₁).hom ≫ eqToHom e ≫ (c₂ ≪≫ τ₂).inv))))
    (X : HomotopyCategory CU c) :
    IsIso (((mateEquiv hadj hadj').symm
      (TwoSquare.mk _ _ _ _ (F₁.hom ≫ F₂.inv))).app X) := by
  subst hhadj hhadj' hF₁ hF₂ e
  simp only [eqToHom_refl, Category.id_comp] at hβ
  rw [eqToIso_refl, Iso.trans_refl, Iso.trans_refl,
    DCAG.Homology.mapHomotopyCategoryCompIso_trans_mapHomotopyCategoryIso,
    DCAG.Homology.mapHomotopyCategoryCompIso_trans_mapHomotopyCategoryIso,
    mapHomotopyCategoryAdjunction_ofNatIsoRight, mapHomotopyCategoryAdjunction_ofNatIsoRight]
  exact isIso_mateEquiv_symm_mapHomotopyCategory_app c _ _ _ _ X

end Adjunction

namespace NatTrans

/-- A component of a natural transformation is an isomorphism if the same component of a
heterogeneously equal transformation, between equal functors, is. -/
theorem isIso_app_of_heq {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G F' G' : C ⥤ D} (η : F ⟶ G) (η' : F' ⟶ G') (hF : F = F') (hG : G = G')
    (h : HEq η η') (X : C) (hη' : IsIso (η'.app X)) : IsIso (η.app X) := by
  subst hF hG
  cases h
  exact hη'

end NatTrans

end CategoryTheory
