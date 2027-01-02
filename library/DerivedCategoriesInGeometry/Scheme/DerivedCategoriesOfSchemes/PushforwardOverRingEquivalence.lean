/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/PushforwardOverRingEquivalenceAnyModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardOverRingQuasiCoherent
public import Preliminaries.DerivedCategories.DerivedCategory.SerreNatTransDevissage
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.PullbackModulesExact
public import SchemeTheory.MorphismsOfSchemes.AffineQcohUnit.Unit
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# `Φ` is an equivalence `D_QCoh(𝒪_X) ⥤ D_QCoh(f_* 𝒪_X)`

Let `f : X ⟶ S` be an affine morphism of schemes, `g : (X, 𝒪_X) ⟶ (S, f_* 𝒪_X)` the induced morphism
of ringed spaces and `Φ = Rg_* : D(𝒪_X) ⥤ D(f_* 𝒪_X)`. The unit and the counit of `Lg^* ⊣ Φ` are
isomorphisms on objects with quasi-coherent cohomology, so `Φ` is an equivalence
`D_QCoh(𝒪_X) ⥤ D_QCoh(f_* 𝒪_X)` ([Stacks, Tag 0AVW]), for every model of the derived categories. By
dévissage it suffices to consider quasi-coherent modules, where this is the equivalence
`QCoh(𝒪_X) ≌ QCoh(f_* 𝒪_X)` ([Stacks, Tag 01SB]). The results are in the namespace
`DCAG.AlgebraicGeometry.DerivedAffinePushforward`.

## Main results

* `isIso_mapDerivedCategoryPullbackModulesAdjunction_counit_app`: the counit of `Lg^* ⊣ Φ` is an
  isomorphism on `D_QCoh(𝒪_X)`.
* `isIso_mapDerivedCategoryPullbackModulesAdjunction_unit_app`: the unit of `Lg^* ⊣ Φ` is an
  isomorphism on `D_QCoh(f_* 𝒪_X)`.
* `isEquivalence_derivedQuasicoherentPushforwardOverRing`: `Φ` is an equivalence
  `D_QCoh(𝒪_X) ⥤ D_QCoh(f_* 𝒪_X)`, at any model.

## References

* [Stacks, Tag 0AVW](https://stacks.math.columbia.edu/tag/0AVW)
* [Stacks, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.AffineQcohPushforward
open DCAG.AlgebraicGeometry.AffineQcohEquivalence
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe w u

namespace DCAG.AlgebraicGeometry.DerivedAffinePushforward

/-- A zero module over `f_* 𝒪_X` is quasi-coherent: the free module on the empty index set is a
zero object and is quasi-coherent. -/
theorem containsZero_isQuasicoherent_pushforwardRing {X S : Scheme.{u}} (f : X ⟶ S) :
    (SheafOfModules.isQuasicoherent (pushforwardRing f.base X.ringCatSheaf)).ContainsZero := by
  refine ⟨SheafOfModules.free (R := pushforwardRing f.base X.ringCatSheaf) (PEmpty : Type u),
    ?_, inferInstance⟩
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ (fun n ↦ n.elim)

variable {X S : Scheme.{u}} (f : X ⟶ S)
  [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} S.ringCatSheaf)]

/-- The functor `𝒢 ↦ f^*𝒢 ⊗_{f^*f_*𝒪_X} 𝒪_X`, quasi-inverse to `f_*` on quasi-coherent modules, is
additive, being a left adjoint. -/
instance pullbackModules_additive : (pullbackModules f).Additive :=
  (AffineQcohEquivalence.pullbackPushforwardAdjunction f).left_adjoint_additive

variable [IsAffineHom f]

/-- The adjunction `Lg^* ⊣ Φ` of derived categories that the adjunction `g^* ⊣ f_*` with `g^*` exact
induces. -/
def mapDerivedCategoryPullbackModulesAdjunction :
    (pullbackModules f).mapDerivedCategory ⊣ derivedPushforwardOverRing.{w} f :=
  DCAG.DerivedFunctor.derivedAdjunction (AffineQcohEquivalence.pullbackPushforwardAdjunction f)
    (derivedPushforwardOverRing.{w} f) (derivedPushforwardOverRingUnit.{w} f)
    (exists_quasiIso_isKInjective_ringCatSheaf X)

/-- A morphism of complexes which is termwise invertible becomes invertible in the homotopy
category. -/
private theorem isIso_quotient_map_of_isIso_f {C : Type*} [Category C] [Preadditive C]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (h : ∀ n, IsIso (φ.f n)) :
    IsIso ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map φ) :=
  have := HomologicalComplex.Hom.isIso_of_components φ
  inferInstance

omit [HasDerivedCategory (SheafOfModules S.ringCatSheaf)] in
/-- `Lg^*` carries `D_QCoh(f_* 𝒪_X)` into `D_QCoh(𝒪_X)`: `g^*` is exact and preserves
quasi-coherence. -/
theorem derivedCategoryB_derivedPullbackOverRing_obj
    (E : DerivedCategory (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)))
    (hE : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent (pushforwardRing f.base X.ringCatSheaf)) E) :
    DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf)
      ((pullbackModules f).mapDerivedCategory.obj E) := fun n ↦
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (((pullbackModules f).mapDerivedCategoryCompHomologyFunctorIso n).app E).symm
    (RestrictEquivalence.isQuasicoherent_pullbackModules f _ (hE n))

omit [HasDerivedCategory (SheafOfModules S.ringCatSheaf)] in
/-- The unit of `Lg^* ⊣ Φ` at an object of the homotopy category, in terms of the unit of
`g^* ⊣ f_*`. -/
private theorem mapDerivedCategoryPullbackModulesAdjunction_unit_app_comp
    (L : HomotopyCategory (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf))
      (ComplexShape.up ℤ)) :
    (mapDerivedCategoryPullbackModulesAdjunction.{w} f).unit.app (DerivedCategory.Qh.obj L) ≫
        (derivedPushforwardOverRing.{w} f).map
          ((pullbackModules f).mapDerivedCategoryFactorsh.hom.app L) =
      DerivedCategory.Qh.map ((Adjunction.mapHomotopyCategoryAdjunction
          (AffineQcohEquivalence.pullbackPushforwardAdjunction f)
            (ComplexShape.up ℤ)).unit.app L) ≫
        (derivedPushforwardOverRingUnit.{w} f).app
          (((pullbackModules f).mapHomotopyCategory (ComplexShape.up ℤ)).obj L) :=
  DCAG.DerivedFunctor.derivedAdjunction_unit_app
    (AffineQcohEquivalence.pullbackPushforwardAdjunction f)
    (derivedPushforwardOverRing.{w} f) (derivedPushforwardOverRingUnit.{w} f)
    (exists_quasiIso_isKInjective_ringCatSheaf X) L

omit [HasDerivedCategory (SheafOfModules S.ringCatSheaf)] in
/-- The counit of `Lg^* ⊣ Φ` at an object of the homotopy category, in terms of the counit of
`g^* ⊣ f_*`. -/
private theorem comp_mapDerivedCategoryPullbackModulesAdjunction_counit_app
    (L : HomotopyCategory (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) :
    (pullbackModules f).mapDerivedCategory.map ((derivedPushforwardOverRingUnit.{w} f).app L) ≫
        (mapDerivedCategoryPullbackModulesAdjunction.{w} f).counit.app
          (DerivedCategory.Qh.obj L) =
      (pullbackModules f).mapDerivedCategoryFactorsh.hom.app
          (((pushforwardModules.{u} f.base X.ringCatSheaf).mapHomotopyCategory
            (ComplexShape.up ℤ)).obj L) ≫
        DerivedCategory.Qh.map ((Adjunction.mapHomotopyCategoryAdjunction
          (AffineQcohEquivalence.pullbackPushforwardAdjunction f)
            (ComplexShape.up ℤ)).counit.app L) :=
  DCAG.DerivedFunctor.derivedAdjunction_counit_app
    (AffineQcohEquivalence.pullbackPushforwardAdjunction f)
    (derivedPushforwardOverRing.{w} f) (derivedPushforwardOverRingUnit.{w} f)
    (exists_quasiIso_isKInjective_ringCatSheaf X) L

/-- The unit of `Lg^* ⊣ Φ` is an isomorphism at every complex of quasi-coherent `f_* 𝒪_X`-modules.
-/
theorem isIso_mapDerivedCategoryPullbackModulesAdjunction_unit_app_of_isQuasicoherent
    (K : CochainComplex (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)) ℤ)
    (hqc : ∀ n : ℤ, (K.X n).IsQuasicoherent) :
    IsIso ((mapDerivedCategoryPullbackModulesAdjunction.{w} f).unit.app (DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))) := by
  have hβ : IsIso ((derivedPushforwardOverRingUnit.{w} f).app
      (((pullbackModules f).mapHomotopyCategory (ComplexShape.up ℤ)).obj
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))) :=
    isIso_derivedPushforwardOverRingUnit_app_of_isAffineHom.{w} f
      (((pullbackModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) fun n ↦
        RestrictEquivalence.isQuasicoherent_pullbackModules f _ (hqc n)
  have : IsIso ((Adjunction.mapHomotopyCategoryAdjunction
      (AffineQcohEquivalence.pullbackPushforwardAdjunction f)
      (ComplexShape.up ℤ)).unit.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) :=
    isIso_quotient_map_of_isIso_f ((Adjunction.mapHomologicalComplexAdjunction
      (AffineQcohEquivalence.pullbackPushforwardAdjunction f)
      (ComplexShape.up ℤ)).unit.app K) fun n ↦
      AffineQcohUnit.isIso_unit_app_of_isQuasicoherent f _ (hqc n)
  have : IsIso ((mapDerivedCategoryPullbackModulesAdjunction.{w} f).unit.app (DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) ≫
        (derivedPushforwardOverRing.{w} f).map
          ((pullbackModules f).mapDerivedCategoryFactorsh.hom.app
            ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))) := by
    rw [mapDerivedCategoryPullbackModulesAdjunction_unit_app_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    ((derivedPushforwardOverRing.{w} f).map ((pullbackModules f).mapDerivedCategoryFactorsh.hom.app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)))

/-- The counit of `Lg^* ⊣ Φ` is an isomorphism at every complex of quasi-coherent `𝒪_X`-modules. -/
theorem isIso_mapDerivedCategoryPullbackModulesAdjunction_counit_app_of_isQuasicoherent
    (K : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ)
    (hqc : ∀ n : ℤ, (K.X n).IsQuasicoherent) :
    IsIso ((mapDerivedCategoryPullbackModulesAdjunction.{w} f).counit.app (DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))) := by
  have := isIso_derivedPushforwardOverRingUnit_app_of_isAffineHom.{w} f K hqc
  have : IsIso ((Adjunction.mapHomotopyCategoryAdjunction
      (AffineQcohEquivalence.pullbackPushforwardAdjunction f)
      (ComplexShape.up ℤ)).counit.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) :=
    isIso_quotient_map_of_isIso_f ((Adjunction.mapHomologicalComplexAdjunction
      (AffineQcohEquivalence.pullbackPushforwardAdjunction f)
      (ComplexShape.up ℤ)).counit.app K) fun n ↦
      PushforwardColimits.isIso_counit_app_of_isQuasicoherent f _ (hqc n)
  have : IsIso ((pullbackModules f).mapDerivedCategory.map
      ((derivedPushforwardOverRingUnit.{w} f).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) ≫
      (mapDerivedCategoryPullbackModulesAdjunction.{w} f).counit.app (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))) := by
    rw [comp_mapDerivedCategoryPullbackModulesAdjunction_counit_app]
    infer_instance
  exact IsIso.of_isIso_comp_left ((pullbackModules f).mapDerivedCategory.map
    ((derivedPushforwardOverRingUnit.{w} f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))) _

/-! ### Invertibility of the unit and counit on `D_QCoh` -/

/-- Every term of a complex concentrated in one degree lies in a property containing the zero
objects as soon as the nonzero term does. -/
theorem _root_.CategoryTheory.ObjectProperty.prop_single_obj_X {C : Type*} [Category C]
    [Abelian C] (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [P.ContainsZero] (M : C)
      (hM : P M)
    (i n : ℤ) :
    P (((CochainComplex.singleFunctor C i).obj M).X n) := by
  by_cases h : n = i
  · subst h
    exact P.prop_of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n M).symm hM
  · exact P.prop_of_iso
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) i M n h).isoZero.symm
      (ObjectProperty.prop_zero _)

/-- The object `M` in the degree `i` of a derived category is represented by the complex
concentrated in the degree `i`. -/
def _root_.DerivedCategory.singleFunctorObjIsoQh {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (M : C) (i : ℤ) :
    (DerivedCategory.singleFunctor C i).obj M ≅ DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor C i).obj M)) :=
  (DerivedCategory.singleFunctorIsoCompQ C i).app M ≪≫
    ((DerivedCategory.quotientCompQhIso C).app _).symm

/-- `Φ` commutes with the shift, as a right derived functor. -/
local instance instCommShiftDerivedPushforwardOverRing :
    (derivedPushforwardOverRing.{w} f).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift (derivedPushforwardOverRing.{w} f)
    (derivedPushforwardOverRingUnit.{w} f)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) ℤ

/-- `Φ` is triangulated, as a right derived functor of an additive functor out of a Grothendieck
abelian category. -/
local instance derivedPushforwardOverRing_isTriangulated :
    (derivedPushforwardOverRing.{w} f).IsTriangulated :=
  DCAG.Injectives.rightDerivedFunctor_isTriangulated
    (pushforwardModules.{u} f.base X.ringCatSheaf) (derivedPushforwardOverRing.{w} f)
    (derivedPushforwardOverRingUnit.{w} f)

/-- For `f` affine the counit `Lg^* Φ E ⟶ E` is an isomorphism for `E` in `D_QCoh(𝒪_X)`. -/
theorem isIso_mapDerivedCategoryPullbackModulesAdjunction_counit_app
    (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hE : DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf) E) :
    IsIso ((mapDerivedCategoryPullbackModulesAdjunction.{w} f).counit.app E) := by
  have := containsZero_isQuasicoherent X
  have h (E) (hE : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) E) (j : ℤ)
      (hj : IsZero ((DerivedCategory.homologyFunctor _ j).obj E)) :
      IsZero ((DerivedCategory.homologyFunctor _ j).obj
        ((pullbackModules f).mapDerivedCategory.obj ((derivedPushforwardOverRing.{w} f).obj E))) :=
    ((pullbackModules f).map_isZero
      ((isZero_homologyFunctor_derivedPushforwardOverRing_iff_of_isAffineHom.{w} f E hE j).2
        hj)).of_iso (((pullbackModules f).mapDerivedCategoryCompHomologyFunctorIso j).app _)
  refine DerivedCategory.isIso_app_of_derivedCategoryB
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) _
    (fun E hE n hn ↦ (DerivedCategory.isLE_iff _ n).2 fun j hj ↦
      h E hE j (E.isZero_of_isLE n j hj))
    (fun E hE n hn ↦ (DerivedCategory.isGE_iff _ n).2 fun j hj ↦
      h E hE j (E.isZero_of_isGE n j hj))
    (fun _ _ _ h ↦ h) (fun _ _ _ h ↦ h) (fun M i hM ↦ ?_) E hE
  · rw [NatTrans.isIso_app_iff_of_iso _ (DerivedCategory.singleFunctorObjIsoQh M i)]
    exact isIso_mapDerivedCategoryPullbackModulesAdjunction_counit_app_of_isQuasicoherent.{w} f _
      (ObjectProperty.prop_single_obj_X (SheafOfModules.isQuasicoherent X.ringCatSheaf) M hM i)

/-- For `f` affine the unit `E ⟶ Φ Lg^* E` is an isomorphism for `E` in `D_QCoh(f_* 𝒪_X)`. -/
theorem isIso_mapDerivedCategoryPullbackModulesAdjunction_unit_app
    (E : DerivedCategory (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)))
    (hE : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent (pushforwardRing f.base X.ringCatSheaf)) E) :
    IsIso ((mapDerivedCategoryPullbackModulesAdjunction.{w} f).unit.app E) := by
  have := containsZero_isQuasicoherent X
  have := containsZero_isQuasicoherent_pushforwardRing f
  have h (E) (hE : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent (pushforwardRing f.base X.ringCatSheaf)) E) (j : ℤ)
      (hj : IsZero ((DerivedCategory.homologyFunctor _ j).obj E)) :
      IsZero ((DerivedCategory.homologyFunctor _ j).obj
        ((derivedPushforwardOverRing.{w} f).obj ((pullbackModules f).mapDerivedCategory.obj E))) :=
    (isZero_homologyFunctor_derivedPushforwardOverRing_iff_of_isAffineHom.{w} f _
      (derivedCategoryB_derivedPullbackOverRing_obj f E hE) j).2
      (((pullbackModules f).map_isZero hj).of_iso
        (((pullbackModules f).mapDerivedCategoryCompHomologyFunctorIso j).app _))
  refine DerivedCategory.isIso_app_of_derivedCategoryB
    (SheafOfModules.isQuasicoherent (pushforwardRing f.base X.ringCatSheaf)) _
    (fun _ _ _ h ↦ h) (fun _ _ _ h ↦ h)
    (fun E hE n hn ↦ (DerivedCategory.isLE_iff _ n).2 fun j hj ↦
      h E hE j (E.isZero_of_isLE n j hj))
    (fun E hE n hn ↦ (DerivedCategory.isGE_iff _ n).2 fun j hj ↦
      h E hE j (E.isZero_of_isGE n j hj)) (fun M i hM ↦ ?_) E hE
  · rw [NatTrans.isIso_app_iff_of_iso _ (DerivedCategory.singleFunctorObjIsoQh M i)]
    exact isIso_mapDerivedCategoryPullbackModulesAdjunction_unit_app_of_isQuasicoherent.{w} f _
      (ObjectProperty.prop_single_obj_X
        (SheafOfModules.isQuasicoherent (pushforwardRing f.base X.ringCatSheaf)) M hM i)

/-! ### The equivalence -/

/-- `Lg^*` as a functor `D_QCoh(f_* 𝒪_X) ⥤ D_QCoh(𝒪_X)`. -/
def derivedQuasicoherentPullbackOverRing :
    (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent
        (pushforwardRing f.base X.ringCatSheaf))).FullSubcategory ⥤
      (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (pullbackModules f).mapDerivedCategory)
    (fun E ↦ derivedCategoryB_derivedPullbackOverRing_obj f E.obj E.property)

/-- [Stacks, Tag 0AVW], the equivalence. For an affine morphism `f : X ⟶ S`, the functor
`Φ : D_QCoh(𝒪_X) ⥤ D_QCoh(f_* 𝒪_X)` induced by direct image is an equivalence of categories, with
quasi-inverse `Lg^*` for `g : (X, 𝒪_X) ⟶ (S, f_* 𝒪_X)`. The other statement of the tag is
`derivedPushforwardOverRingCompRestrictScalarsIso`. -/
theorem isEquivalence_derivedQuasicoherentPushforwardOverRing :
    (derivedQuasicoherentPushforwardOverRing.{w} f).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (derivedQuasicoherentPushforwardOverRing.{w} f)
    (derivedQuasicoherentPullbackOverRing f)
    (NatIso.ofComponents (fun E ↦
      ObjectProperty.isoMk _ (@asIso _ _ _ _
        ((mapDerivedCategoryPullbackModulesAdjunction.{w} f).counit.app E.obj)
        (isIso_mapDerivedCategoryPullbackModulesAdjunction_counit_app.{w} f E.obj E.property)))
      fun {E₁ E₂ : (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory} (φ : E₁ ⟶ E₂) ↦
        by
          apply ObjectProperty.hom_ext
          exact (mapDerivedCategoryPullbackModulesAdjunction.{w} f).counit.naturality φ.hom).symm
    (NatIso.ofComponents (fun E ↦
      ObjectProperty.isoMk _ (@asIso _ _ _ _
        ((mapDerivedCategoryPullbackModulesAdjunction.{w} f).unit.app E.obj)
        (isIso_mapDerivedCategoryPullbackModulesAdjunction_unit_app.{w} f E.obj E.property)))
      fun {E₁ E₂ : (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent
          (pushforwardRing f.base X.ringCatSheaf))).FullSubcategory} (φ : E₁ ⟶ E₂) ↦
        by
          apply ObjectProperty.hom_ext
          exact (mapDerivedCategoryPullbackModulesAdjunction.{w} f).unit.naturality
            φ.hom).symm).isEquivalence_functor

end DCAG.AlgebraicGeometry.DerivedAffinePushforward
