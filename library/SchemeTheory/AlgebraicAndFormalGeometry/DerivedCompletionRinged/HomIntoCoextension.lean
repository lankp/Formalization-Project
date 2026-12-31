/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/DerivedCompletionRinged/HomIntoCoextension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluatingSections
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.HomComplexTargetIso
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsExactness
public import Preliminaries.ModulesOnSites.Sheaf.CoextendScalarsRestriction
public import Preliminaries.ModulesOnSites.Sheaf.RestrictCoextendScalarsComplex
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.SitesAndSheaves.GlobalSections
public import SchemeTheory.ConstructionsOfSchemes.QcohOverAlgebra.RestrictScalars
import Preliminaries.Categories.MorphismProperty.NatIsoTransport
import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
import Preliminaries.CohomologyOnSites.InternalHom.PushforwardAlongEquivalence
import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
import Preliminaries.ModulesOnSites.Sheaf.InternalHomSiteEquivalence
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits

/-!
# Morphisms to `SheafHom_𝒪(𝒪', I)`

Let `𝒪 ⟶ 𝒪'` be a homomorphism of sheaves of commutative rings on a site.

## Main definitions

* `AlgebraicGeometry.RingedSite.coextHomComplexIso`: the isomorphism `SheafHom_{𝒪'}(L,
  SheafHom_𝒪(𝒪', I)) ≅ SheafHom_𝒪(L, I)` for complexes `L` of `𝒪'`-modules and `I` of `𝒪`-modules.

## Main results

* `AlgebraicGeometry.RingedSite.isKInjective_coeffCoextendComplex`: `SheafHom_𝒪(𝒪', I)` is
  K-injective if `I` is.

## References

* [Stacks Project, Tag 0996](https://stacks.math.columbia.edu/tag/0996)
* [Stacks Project, Tag 093Z](https://stacks.math.columbia.edu/tag/093Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.CoextendScalars DCAG.PresheafOfModules.CoextendScalars

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible]
  CategoryTheory.sheafCompose
  ModuleCat.restrictScalars
  ModuleCat.RestrictScalars.obj'
  PresheafOfModules.presheaf
  PresheafOfModules.toPresheaf
  PresheafOfModules.restrictScalars
  PresheafOfModules.restrictScalarsObj
  SheafOfModules.overFunctor
  SheafOfModules.toSheaf
  SheafOfModules.forget

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u}) (O' : Sheaf X.J CommRingCat.{u}) (φ₀ : X.O ⟶ O')

/-- The ringed site with the category of `X` and the structure sheaf `O'`. -/
abbrev coeffSite : RingedSite.{u, u, u} := { C := X.C, J := X.J, O := O' }

/-- The homomorphism `φ₀ : 𝒪 ⟶ 𝒪'` of sheaves of rings. -/
abbrev coeffHom :
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⟶ (DCAG.SheafOfModules.Tensor.ringSheaf O') :=
  (sheafCompose X.J (forget₂ CommRingCat RingCat.{u})).map φ₀

/-- Restriction of scalars from `𝒪'` to `𝒪`. -/
abbrev coeffRestrict :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O') ⥤
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  SheafOfModules.restrictScalars.{u} (coeffHom X O' φ₀)

/-- The functor `F ↦ SheafHom_𝒪(𝒪', F)` from `𝒪`-modules to `𝒪'`-modules. -/
abbrev coeffCoextend :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O') :=
  coextendScalars.{u} (coeffHom X O' φ₀)

/-- Restriction of scalars on complexes. -/
abbrev coeffRestrictComplex :=
  (coeffRestrict X O' φ₀).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The functor `I ↦ SheafHom_𝒪(𝒪', I)` on complexes. -/
abbrev coeffCoextendComplex :=
  (coeffCoextend X O' φ₀).mapHomologicalComplex (ComplexShape.up ℤ)

variable (L : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O')) ℤ)
  (I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)

/-- The complex `SheafHom_𝒪(𝒪', I)` commutes with localization to `U`. -/
def coextOverComplexIso (U : X.C) :
    restrictComplex (coeffSite X O') ((coeffCoextendComplex X O' φ₀).obj I) U ≅
      ((coextendScalars.{u} (sliceHom (coeffHom X O' φ₀) U)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (restrictComplex X I U) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ sheafCoextOverIso (coeffHom X O' φ₀) U (I.X n))
    (fun n m _ ↦ (coextOverHom_naturality (coeffHom X O' φ₀) U (I.d n m)).symm)

/-- The sections on `U` of `SheafHom_{𝒪'}(L, SheafHom_𝒪(𝒪', I))` are those of `SheafHom_𝒪(L, I)`. -/
def coextSectionIso (U : X.C) :
    sectionComplex (coeffSite X O')
        (sheafHomComplex (coeffSite X O') L ((coeffCoextendComplex X O' φ₀).obj I)).obj U ≅
      sectionComplex X (sheafHomComplex X ((coeffRestrictComplex X O' φ₀).obj L) I).obj U :=
  (sheafHomComplex (coeffSite X O') L ((coeffCoextendComplex X O' φ₀).obj I)).sectionsIso U ≪≫
    CochainComplex.HomComplex.targetIso _ (coextOverComplexIso X O' φ₀ I U) ≪≫
    (homComplexRestrictCoextendIso (sliceHom (coeffHom X O' φ₀) U)
      (restrictComplex (coeffSite X O') L U) (restrictComplex X I U)).symm ≪≫
    ((sheafHomComplex X ((coeffRestrictComplex X O' φ₀).obj L) I).sectionsIso U).symm

section Adjunction

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {O O'' : Sheaf J RingCat.{u}}

/-- The inverse of the bijection of the adjunction maps `β` to `y ↦ β(y)(1)`. -/
theorem adjHomEquiv_symm_val_app_apply (ψ : O ⟶ O'')
    (G : SheafOfModules.{u} O'') (F : SheafOfModules.{u} O)
    (β : G ⟶ (coextendScalars ψ).obj F) (Y : Cᵒᵖ) (y : G.val.obj Y) :
    (((((restrictScalarsCoextendScalarsAdjunction ψ).homEquiv G F).symm) β).val.app Y).hom y =
      invSecVal ψ.hom F.val Y ((β.val.app Y).hom y) := by
  rw [show ((restrictScalarsCoextendScalarsAdjunction ψ).homEquiv G F) =
      coextendScalarsSheafHomEquiv ψ G F from by
    simp only [DCAG.SheafOfModules.CoextendScalars.restrictScalarsCoextendScalarsAdjunction,
      Adjunction.mkOfHomEquiv_homEquiv]]
  rfl

/-- The inverse of the isomorphism of complexes of morphisms, in each degree. -/
theorem homComplexRestrictCoextend_inv_v (ψ : O ⟶ O'')
    (A : CochainComplex (SheafOfModules.{u} O'') ℤ)
    (B : CochainComplex (SheafOfModules.{u} O) ℤ) (n : ℤ)
    (z : CochainComplex.HomComplex.Cochain A
      (((coextendScalars ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj B) n)
    (p q : ℤ) (hpq : p + n = q) :
    (AddCommGrpCat.Hom.hom ((homComplexRestrictCoextendIso ψ A B).inv.f n) z).v p q hpq =
      ((restrictScalarsCoextendScalarsAdjunction ψ).homEquiv (A.X p) (B.X q)).symm
        (z.v p q hpq) :=
  rfl

end Adjunction

/-- `coextSectionIso` in terms of cochains. -/
theorem coextSectionIso_cochain (U : X.C) (n : ℤ)
    (t : ((sheafHomComplex (coeffSite X O') L
      ((coeffCoextendComplex X O' φ₀).obj I)).obj.X n).val.obj (op U)) :
    AddCommGrpCat.Hom.hom
        (((sheafHomComplex X ((coeffRestrictComplex X O' φ₀).obj L) I).sectionsIso U).hom.f n)
        (AddCommGrpCat.Hom.hom ((coextSectionIso X O' φ₀ L I U).hom.f n) t) =
      AddCommGrpCat.Hom.hom
        ((homComplexRestrictCoextendIso (sliceHom (coeffHom X O' φ₀) U)
          (restrictComplex (coeffSite X O') L U) (restrictComplex X I U)).inv.f n)
        (AddCommGrpCat.Hom.hom
          ((CochainComplex.HomComplex.targetIso _ (coextOverComplexIso X O' φ₀ I U)).hom.f n)
          (AddCommGrpCat.Hom.hom
            (((sheafHomComplex (coeffSite X O') L
              ((coeffCoextendComplex X O' φ₀).obj I)).sectionsIso U).hom.f n) t)) :=
  Iso.inv_hom_id_apply ((HomologicalComplex.eval _ _ n).mapIso
    ((sheafHomComplex X ((coeffRestrictComplex X O' φ₀).obj L) I).sectionsIso U)) _

/-- `coextSectionIso` maps a cochain with values in `SheafHom_𝒪(𝒪', I)` to its values at `1`. -/
theorem coextSectionIso_apply (U : X.C) (n p q : ℤ) (hpq : p + n = q)
    (t : ((sheafHomComplex (coeffSite X O') L
      ((coeffCoextendComplex X O' φ₀).obj I)).obj.X n).val.obj (op U))
    {W : X.C} (g : W ⟶ U) (x : (L.X p).val.obj (op W)) :
    (((AddCommGrpCat.Hom.hom
        (((sheafHomComplex X ((coeffRestrictComplex X O' φ₀).obj L) I).sectionsIso U).hom.f n)
        (AddCommGrpCat.Hom.hom
          ((coextSectionIso X O' φ₀ L I U).hom.f n) t)).v p q hpq).val.app
        (op (Over.mk g))) x =
      invSecVal (coeffHom X O' φ₀).hom (I.X q).val (op W)
        ((((AddCommGrpCat.Hom.hom
          (((sheafHomComplex (coeffSite X O') L
            ((coeffCoextendComplex X O' φ₀).obj I)).sectionsIso U).hom.f n) t).v
            p q hpq).val.app (op (Over.mk g))) x) := by
  refine Eq.trans (congrArg
    (fun c ↦ (((CochainComplex.HomComplex.Cochain.v c p q hpq).val.app
      (op (Over.mk g))).hom x)) (coextSectionIso_cochain X O' φ₀ L I U n t)) ?_
  refine Eq.trans (congrArg (fun m ↦ ((m.val.app (op (Over.mk g))).hom x))
    (homComplexRestrictCoextend_inv_v (sliceHom (coeffHom X O' φ₀) U)
      (restrictComplex (coeffSite X O') L U) (restrictComplex X I U) n _ p q hpq)) ?_
  refine Eq.trans (adjHomEquiv_symm_val_app_apply (sliceHom (coeffHom X O' φ₀) U)
    ((restrictComplex (coeffSite X O') L U).X p) ((restrictComplex X I U).X q) _
    (op (Over.mk g)) x) ?_
  refine Eq.trans (congrArg
    (fun m : (restrictComplex (coeffSite X O') L U).X p ⟶
        (coextendScalars (sliceHom (coeffHom X O' φ₀) U)).obj
          ((restrictComplex X I U).X q) ↦
      invSecVal (sliceHom (coeffHom X O' φ₀) U).hom ((restrictComplex X I U).X q).val
        (op (Over.mk g)) ((m.val.app (op (Over.mk g))).hom x))
    (CochainComplex.HomComplex.targetIso_hom_apply_v
      (restrictComplex (coeffSite X O') L U) (coextOverComplexIso X O' φ₀ I U) n _ p q hpq)) ?_
  exact coextOverHom_app_apply (coeffHom X O' φ₀) U (I.X q) (op (Over.mk g)) _
    (op (Over.mk (𝟙 (Over.mk g)))) 1

/-- `φ₀` respects restriction of sections. -/
theorem coeffHom_naturality_apply {W U : X.C} (g : W ⟶ U)
    (r : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op U)) :
    (coeffHom X O' φ₀).hom.app (op W)
        ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.map g.op r) =
      (DCAG.SheafOfModules.Tensor.ringSheaf O').obj.map g.op
        ((coeffHom X O' φ₀).hom.app (op U) r) :=
  ConcreteCategory.congr_hom ((coeffHom X O' φ₀).hom.naturality g.op) r

/-- `coextSectionIso` is linear over `𝒪(U)`. -/
theorem coextSectionIso_smul (U : X.C) (n : ℤ)
    (r : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op U))
    (t : ((((coeffRestrictComplex X O' φ₀).obj (sheafHomComplex (coeffSite X O') L
      ((coeffCoextendComplex X O' φ₀).obj I)).obj).X n).val.obj (op U))) :
    AddCommGrpCat.Hom.hom ((coextSectionIso X O' φ₀ L I U).hom.f n) (r • t) =
      r • (show ((sheafHomComplex X ((coeffRestrictComplex X O' φ₀).obj L) I).obj.X n).val.obj
        (op U) from AddCommGrpCat.Hom.hom ((coextSectionIso X O' φ₀ L I U).hom.f n) t) := by
  refine homSection_ext X (sheafHomComplex X ((coeffRestrictComplex X O' φ₀).obj L) I) U n
    fun p q hpq W g x ↦ ?_
  refine Eq.trans (coextSectionIso_apply X O' φ₀ L I U n p q hpq (r • t) g x) ?_
  refine Eq.trans (congrArg (invSecVal (coeffHom X O' φ₀).hom (I.X q).val (op W))
    ((sheafHomComplex (coeffSite X O') L
      ((coeffCoextendComplex X O' φ₀).obj I)).smul_natural U
        ((coeffHom X O' φ₀).hom.app (op U) r) n p q hpq t g x)) ?_
  refine Eq.trans (invSecVal_smul (coeffHom X O' φ₀).hom (I.X q).val (op W) _ _) ?_
  refine Eq.trans (congrArg
    (fun a ↦ ((((AddCommGrpCat.Hom.hom
        (((sheafHomComplex (coeffSite X O') L
          ((coeffCoextendComplex X O' φ₀).obj I)).sectionsIso U).hom.f n) t).v
          p q hpq).val.app (op (Over.mk g))) x).app (op (Over.mk (𝟙 W))) a)
    (coeffHom_naturality_apply X O' φ₀ g r).symm) ?_
  refine Eq.trans (invSecVal_smul_left (coeffHom X O' φ₀).hom (I.X q).val (op W)
    ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.map g.op r) _) ?_
  refine Eq.trans (congrArg (fun z : (I.X q).val.obj (op W) ↦
    ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.map g.op r) • z)
    (coextSectionIso_apply X O' φ₀ L I U n p q hpq t g x).symm) ?_
  exact ((sheafHomComplex X ((coeffRestrictComplex X O' φ₀).obj L) I).smul_natural U r
    n p q hpq _ g x).symm

/-- `coextSectionIso` in degree `n`, as an isomorphism of `𝒪(U)`-modules. -/
def coextSectionLinearEquiv (U : X.C) (n : ℤ) :
    ((((coeffRestrictComplex X O' φ₀).obj (sheafHomComplex (coeffSite X O') L
        ((coeffCoextendComplex X O' φ₀).obj I)).obj).X n).val.obj (op U))
      ≃ₗ[(DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (op U)]
      (((sheafHomComplex X ((coeffRestrictComplex X O' φ₀).obj L) I).obj.X n).val.obj
        (op U)) where
  toFun := AddCommGrpCat.Hom.hom ((coextSectionIso X O' φ₀ L I U).hom.f n)
  invFun := AddCommGrpCat.Hom.hom ((coextSectionIso X O' φ₀ L I U).inv.f n)
  left_inv := Iso.hom_inv_id_apply ((HomologicalComplex.eval _ _ n).mapIso
    (coextSectionIso X O' φ₀ L I U))
  right_inv := Iso.inv_hom_id_apply ((HomologicalComplex.eval _ _ n).mapIso
    (coextSectionIso X O' φ₀ L I U))
  map_add' := map_add _
  map_smul' := coextSectionIso_smul X O' φ₀ L I U n

/-- `coextSectionLinearEquiv` respects restriction of sections. -/
theorem coextSectionLinearEquiv_natural (n : ℤ) {V U : X.C} (i : V ⟶ U)
    (t : ((((coeffRestrictComplex X O' φ₀).obj (sheafHomComplex (coeffSite X O') L
      ((coeffCoextendComplex X O' φ₀).obj I)).obj).X n).val.obj (op U))) :
    coextSectionLinearEquiv X O' φ₀ L I V n
        ((((coeffRestrictComplex X O' φ₀).obj (sheafHomComplex (coeffSite X O') L
          ((coeffCoextendComplex X O' φ₀).obj I)).obj).X n).val.map i.op t) =
      (((sheafHomComplex X ((coeffRestrictComplex X O' φ₀).obj L) I).obj.X n).val.map i.op)
        (coextSectionLinearEquiv X O' φ₀ L I U n t) := by
  refine homSection_ext X (sheafHomComplex X ((coeffRestrictComplex X O' φ₀).obj L) I) V n
    fun p q hpq W g x ↦ ?_
  refine Eq.trans (coextSectionIso_apply X O' φ₀ L I V n p q hpq _ g x) ?_
  refine Eq.trans (congrArg (invSecVal (coeffHom X O' φ₀).hom (I.X q).val (op W))
    ((sheafHomComplex (coeffSite X O') L
      ((coeffCoextendComplex X O' φ₀).obj I)).restrict_natural i n p q hpq t g x).symm) ?_
  refine Eq.trans (coextSectionIso_apply X O' φ₀ L I U n p q hpq t (g ≫ i) x).symm ?_
  exact (sheafHomComplex X ((coeffRestrictComplex X O' φ₀).obj L) I).restrict_natural i
    n p q hpq _ g x

/-- The complex `SheafHom_{𝒪'}(L, SheafHom_𝒪(𝒪', I))`, with scalars restricted to `𝒪`. -/
abbrev coextSource :=
  (coeffRestrictComplex X O' φ₀).obj
    (sheafHomComplex (coeffSite X O') L ((coeffCoextendComplex X O' φ₀).obj I)).obj

/-- The complex `SheafHom_𝒪(L, I)`. -/
abbrev coextTarget := (sheafHomComplex X ((coeffRestrictComplex X O' φ₀).obj L) I).obj

/-- The differential of the complex of sections. -/
theorem sectionComplex_d_apply (Z : RingedSite.{u, u, u})
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)) ℤ)
    (U : Z.C) (n m : ℤ)
    (t : (K.X n).val.obj (op U)) :
    AddCommGrpCat.Hom.hom ((sectionComplex Z K U).d n m) t =
      ((K.d n m).val.app (op U)).hom t :=
  rfl

/-- `coextSectionIso` as a morphism of complexes. -/
def coextSectionComparison (U : X.C) :
    sectionComplex (coeffSite X O') (sheafHomComplex (coeffSite X O') L
        ((coeffCoextendComplex X O' φ₀).obj I)).obj U ⟶
      sectionComplex X (sheafHomComplex X ((coeffRestrictComplex X O' φ₀).obj L) I).obj U :=
  (coextSectionIso X O' φ₀ L I U).hom

/-- Morphisms of the complexes of sections commute with the differentials. -/
theorem sectionComparison_comm_apply (Z : RingedSite.{u, u, u})
    {K K' : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)) ℤ}
    (c : ∀ U : Z.C, sectionComplex Z K U ⟶ sectionComplex Z K' U)
    (U : Z.C) (n m : ℤ) (t : (K.X n).val.obj (op U)) :
    ((K'.d n m).val.app (op U)).hom (AddCommGrpCat.Hom.hom ((c U).f n) t) =
      AddCommGrpCat.Hom.hom ((c U).f m) (((K.d n m).val.app (op U)).hom t) :=
  (sectionComplex_d_apply Z K' U n m _).symm.trans
    ((ConcreteCategory.congr_hom ((c U).comm n m) t).trans
      (congrArg (AddCommGrpCat.Hom.hom ((c U).f m)) (sectionComplex_d_apply Z K U n m t)))

/-- `coextSectionComparison` for the complexes of sections over `𝒪`. -/
def coextSectionFamily (U : X.C) :
    sectionComplex X (coextSource X O' φ₀ L I) U ⟶
      sectionComplex X (coextTarget X O' φ₀ L I) U :=
  coextSectionComparison X O' φ₀ L I U

/-- The morphism `coextHomComplexMap` in degree `n`. -/
def coextHomComplexMapF (n : ℤ) :
    (coextSource X O' φ₀ L I).X n ⟶ (coextTarget X O' φ₀ L I).X n :=
  ⟨{ app U := ModuleCat.ofHom
      (X := ((coextSource X O' φ₀ L I).X n).val.obj U)
      (Y := ((coextTarget X O' φ₀ L I).X n).val.obj U)
      { toFun t := AddCommGrpCat.Hom.hom ((coextSectionFamily X O' φ₀ L I U.unop).f n) t
        map_add' := map_add _
        map_smul' r t := (coextSectionLinearEquiv X O' φ₀ L I U.unop n).map_smul r t }
     naturality {U V} i := by
      ext t
      exact coextSectionLinearEquiv_natural X O' φ₀ L I n i.unop t }⟩

/-- The morphism `SheafHom_{𝒪'}(L, SheafHom_𝒪(𝒪', I)) ⟶ SheafHom_𝒪(L, I)`. -/
def coextHomComplexMap : coextSource X O' φ₀ L I ⟶ coextTarget X O' φ₀ L I where
  f n := coextHomComplexMapF X O' φ₀ L I n
  comm' n m _ := by
    ext U t
    exact sectionComparison_comm_apply X (coextSectionFamily X O' φ₀ L I) U.unop n m t

/-- `coextHomComplexMapF` is an isomorphism on sections. -/
instance isIso_coextHomComplexMapF_val_app (n : ℤ) (U : X.Cᵒᵖ) :
    IsIso ((coextHomComplexMapF X O' φ₀ L I n).val.app U) := by
  have h : (coextHomComplexMapF X O' φ₀ L I n).val.app U =
      (coextSectionLinearEquiv X O' φ₀ L I U.unop n).toModuleIso.hom := rfl
  rw [h]
  infer_instance

/-- `coextHomComplexMapF` is an isomorphism of presheaves of modules. -/
instance isIso_coextHomComplexMapF_val (n : ℤ) :
    IsIso (coextHomComplexMapF X O' φ₀ L I n).val := by
  have h : (coextHomComplexMapF X O' φ₀ L I n).val =
      (PresheafOfModules.isoMk
        (fun U ↦ asIso ((coextHomComplexMapF X O' φ₀ L I n).val.app U))
        (fun _ _ i ↦ (coextHomComplexMapF X O' φ₀ L I n).val.naturality i)).hom := rfl
  rw [h]
  infer_instance

/-- `coextHomComplexMapF` is an isomorphism of sheaves of modules. -/
instance isIso_coextHomComplexMapF (n : ℤ) : IsIso (coextHomComplexMapF X O' φ₀ L I n) :=
  have : IsIso ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).map
      (coextHomComplexMapF X O' φ₀ L I n)) :=
    inferInstanceAs (IsIso (coextHomComplexMapF X O' φ₀ L I n).val)
  (SheafOfModules.fullyFaithfulForget
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).isIso_of_isIso_map
    (coextHomComplexMapF X O' φ₀ L I n)

/-- `coextHomComplexMap` is an isomorphism. -/
instance isIso_coextHomComplexMap : IsIso (coextHomComplexMap X O' φ₀ L I) := by
  have hn (n : ℤ) : IsIso ((coextHomComplexMap X O' φ₀ L I).f n) :=
    inferInstanceAs (IsIso (coextHomComplexMapF X O' φ₀ L I n))
  let := hn
  exact HomologicalComplex.Hom.isIso_of_components _

/-- For a homomorphism `𝒪 ⟶ 𝒪'` of sheaves of rings, a complex `L` of `𝒪'`-modules and a complex `I`
of `𝒪`-modules, `SheafHom_{𝒪'}(L, SheafHom_𝒪(𝒪', I)) ≅ SheafHom_𝒪(L, I)`. -/
def coextHomComplexIso : coextSource X O' φ₀ L I ≅ coextTarget X O' φ₀ L I :=
  asIso (coextHomComplexMap X O' φ₀ L I)

/-- **Stacks Tag 0996(2).** Let `(𝒞, 𝒪)` be a ringed site, let `φ₀ : 𝒪 ⟶ 𝒪'` be a morphism of
sheaves of commutative rings — for instance the localization `𝒪 ⟶ 𝒪_f` at a global section —
let `K ∈ D(𝒪)` and `L ∈ D(𝒪')`. Then

`R SheafHom_𝒪(L, K) = R SheafHom_{𝒪'}(L, R SheafHom_𝒪(𝒪', K))`.

Computing `K` by a K-injective complex `I` of sheaves of `𝒪`-modules, the right-hand side is
the internal Hom complex over `𝒪'` of `L` and of `SheafHom_𝒪(𝒪', I)` = `coeffCoextendComplex`
applied to `I`, the latter representing `R SheafHom_𝒪(𝒪', K)`; the left-hand side is the
internal Hom complex over `𝒪` of the restriction of scalars of `L` and of `I`. The
identification is of complexes of sheaves of `𝒪`-modules and holds for every `I`. -/
@[stacks 0996 "part (2)"]
def derivedSheafHomCoextendScalarsIso :
    DerivedCategory.Q.obj (sheafHomComplex X ((coeffRestrictComplex X O' φ₀).obj L) I).obj ≅
      DerivedCategory.Q.obj ((coeffRestrictComplex X O' φ₀).obj
        (sheafHomComplex (coeffSite X O') L ((coeffCoextendComplex X O' φ₀).obj I)).obj) :=
  DerivedCategory.Q.mapIso (coextHomComplexIso X O' φ₀ L I).symm

/-- If `I` is a K-injective complex of `𝒪`-modules, then `SheafHom_𝒪(𝒪', I)` is a K-injective
complex of `𝒪'`-modules. -/
instance isKInjective_coeffCoextendComplex [I.IsKInjective] :
    CochainComplex.IsKInjective ((coeffCoextendComplex X O' φ₀).obj I) :=
  letI : (coeffCoextend X O' φ₀).Additive :=
    (restrictScalarsCoextendScalarsAdjunction (coeffHom X O' φ₀)).right_adjoint_additive
  CochainComplex.isKInjective_mapHomologicalComplex_of_exact
    (coeffCoextend X O' φ₀) (coeffRestrict X O' φ₀)
    (restrictScalarsCoextendScalarsAdjunction (coeffHom X O' φ₀)) I

end AlgebraicGeometry.RingedSite
