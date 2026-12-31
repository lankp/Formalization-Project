/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/ModelComparisonBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Categories.Adjunction.BaseChangeComparisonFactorization
public import Preliminaries.Categories.Localization.ModelComparisonCounit
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMapAsMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionUnconditional
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional

/-!
# Derived direct and inverse image under the comparison of two derived categories

Let `f` be a morphism of ringed spaces. The isomorphisms `DCAG.DerivedModel.derivedPullbackModelIso`
and `DCAG.DerivedModel.derivedPushforwardModelIso` relate the derived inverse and direct image in
the standard derived categories to those in the derived categories with morphisms in `Type u`. This
file shows that they are compatible with the maps from and to the underived functors, with
composition and with the adjunctions.

## Main results

* `DCAG.DerivedModel.derivedPullbackModelIso_hom_app_comp`: the underived inverse image.
* `DCAG.DerivedModel.map_derivedPushforwardUnit_comp_derivedPushforwardModelIso_hom_app`: the
  underived direct image.
* `DCAG.DerivedModel.derivedPullbackCompIsoCanonical_comp_derivedPullbackModelIso`: composition.
* `DCAG.DerivedModel.map_derivedPushforwardModelIso_comp_counit`: the counits of the adjunctions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u w₁ w₂

namespace DCAG.DerivedModel

/-- The derived category with morphisms in the universe `u`. -/
local notation "small" => DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian _

/-- The standard derived category. -/
local notation "std" => HasDerivedCategory.standard _

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The isomorphism `derivedPullbackModelIso` is compatible with the maps from the derived to the
underived inverse image. -/
theorem derivedPullbackModelIso_hom_app_comp
    (M : HomotopyCategory (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)) :
    (derivedPullbackModelIso f).hom.app
        ((@DerivedCategory.Qh _ _ _ std).obj M) ≫
      (@derivedPullback X Y f small small inferInstance).map
        ((shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing Y))).inv.app M) ≫
      (@derivedPullbackComparison X Y f small small inferInstance).app M =
    (DCAG.Injectives.grothendieckModelEquiv
        (SheafOfModules.{u} (structureSheafRing X))).functor.map
        ((@derivedPullbackComparison X Y f std std inferInstance).app M) ≫
      (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing X))).inv.app
        (((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)).obj M) := by
  have := isLeftDerivedFunctor_comp_isEquivalence
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
    (@derivedPullbackComparison X Y f small small inferInstance)
    (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing Y))).symm
  have h := Functor.leftDerivedNatTrans_app _ _
    ((Functor.associator _ _ _).inv ≫ whiskerRight
      (@derivedPullbackComparison X Y f std std inferInstance)
      (DCAG.Injectives.grothendieckModelEquiv
        (SheafOfModules.{u} (structureSheafRing X))).functor)
    (transportLeftDerivedCounit
      (@derivedPullbackComparison X Y f small small inferInstance)
      (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing Y))).symm)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
      (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing X))).symm).hom M
  simp only [transportLeftDerivedCounit, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Iso.symm_hom, Category.id_comp, Iso.trans_hom,
    Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app] at h
  exact h

/-- The isomorphism `derivedPushforwardModelIso` is compatible with the maps from the underived to
the derived direct image. -/
theorem map_derivedPushforwardUnit_comp_derivedPushforwardModelIso_hom_app
    (N : HomotopyCategory (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) :
    (DCAG.Injectives.grothendieckModelEquiv
        (SheafOfModules.{u} (structureSheafRing Y))).functor.map
        ((@derivedPushforwardUnit X Y f std std).app N) ≫
      (derivedPushforwardModelIso f).hom.app
        ((@DerivedCategory.Qh _ _ _ std).obj N) =
    (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing Y))).inv.app
        (((modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ)).obj N) ≫
      (@derivedPushforwardUnit X Y f small small).app N ≫
      (@derivedPushforward X Y f small small).map
        ((shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing X))).hom.app N) := by
  have := isRightDerivedFunctor_comp_isEquivalence
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))
    (@derivedPushforwardUnit X Y f small small)
    (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing X))).symm
  have h := Functor.rightDerivedNatTrans_app _ _
    (whiskerRight
      (@derivedPushforwardUnit X Y f std std)
      (DCAG.Injectives.grothendieckModelEquiv (SheafOfModules.{u} (structureSheafRing Y))).functor
      ≫ (Functor.associator _ _ _).hom)
    (transportRightDerivedUnit
      (@derivedPushforwardUnit X Y f small small)
      (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing X))).symm)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
      (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing Y))).symm).hom N
  simp only [transportRightDerivedUnit, NatTrans.comp_app,
    Functor.whiskerRight_app, Iso.symm_hom, Iso.symm_inv, Category.comp_id, Iso.trans_hom,
    Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Category.id_comp] at h
  exact h

/-- A quasi-isomorphism of complexes is an isomorphism in the standard derived category. -/
private theorem isIso_Qh_map_quotient_map_of_quasiIso
    {A B : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ} (s : A ⟶ B)
    (hs : QuasiIso s) :
    IsIso ((@DerivedCategory.Qh _ _ _ std).map
      ((HomotopyCategory.quotient _ _).map s)) :=
  Localization.inverts _ (HomotopyCategory.quasiIso _ _) _
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff s).2 hs)

/-- Every object of the standard derived category is isomorphic to a complex on which the derived
and the underived direct image agree. -/
theorem exists_iso_Qh_isIso_derivedPushforwardUnit
    (K : @DerivedCategory _ _ _ (HasDerivedCategory.standard
      (SheafOfModules.{u} (structureSheafRing X)))) :
    ∃ (N : HomotopyCategory (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))
      (_ : K ≅ (@DerivedCategory.Qh _ _ _ std).obj N),
      IsIso ((@derivedPushforwardUnit X Y f std std).app N) := by
  obtain ⟨I, s, hI, hs⟩ := exists_quasiIso_isKInjective X
    ((@DerivedCategory.Qh _ _ _ std).objPreimage K).as
  have := isIso_Qh_map_quotient_map_of_quasiIso s hs
  exact ⟨(HomotopyCategory.quotient _ _).obj I,
    ((@DerivedCategory.Qh _ _ _ std).objObjPreimageIso K).symm ≪≫
      @asIso _ _ _ _ ((@DerivedCategory.Qh _ _ _ std).map
        ((HomotopyCategory.quotient _ _).map s)) this,
    @isIso_derivedPushforwardUnit_app_of_isKInjective X Y f std std I hI⟩

/-- Every object of the standard derived category is isomorphic to a complex on which the derived
and the underived inverse image agree. -/
theorem exists_iso_Qh_isIso_derivedPullbackComparison
    (K : @DerivedCategory _ _ _ (HasDerivedCategory.standard
      (SheafOfModules.{u} (structureSheafRing Y)))) :
    ∃ (M : HomotopyCategory (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
      (_ : K ≅ (@DerivedCategory.Qh _ _ _ std).obj M),
      IsIso ((@derivedPullbackComparison X Y f std std inferInstance).app M) := by
  obtain ⟨P, s, hP, -, hs, -⟩ := DCAG.Cohomology.KFlatDerivedPullback.exists_kFlatResolution Y
    ((@DerivedCategory.Qh _ _ _ std).objPreimage K).as
  have := isIso_Qh_map_quotient_map_of_quasiIso s hs
  exact ⟨(HomotopyCategory.quotient _ _).obj P,
    ((@DerivedCategory.Qh _ _ _ std).objObjPreimageIso K).symm ≪≫
      (@asIso _ _ _ _ ((@DerivedCategory.Qh _ _ _ std).map
        ((HomotopyCategory.quotient _ _).map s)) this).symm,
    @DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat X Y f
      std std P hP⟩

/-- The derived inverse images along equal morphisms are isomorphic. -/
def derivedPullbackCongr {X Z : RingedSpace.{u, u}}
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Z))]
    {h₁ h₂ : X ⟶ Z} (e : h₁ = h₂) : derivedPullback h₁ ≅ derivedPullback h₂ :=
  NatIso.ofComponents (fun K ↦ eqToIso (congrArg (fun h : X ⟶ Z ↦ (derivedPullback h).obj K) e))
    (by subst e; intros; simp)

/-- The components of `derivedPullbackCongr` are the identities. -/
theorem derivedPullbackCongr_hom_app {X Z : RingedSpace.{u, u}}
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Z))]
    {h₁ h₂ : X ⟶ Z} (e : h₁ = h₂)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z))) :
    (derivedPullbackCongr e).hom.app K =
      eqToHom (congrArg (fun h : X ⟶ Z ↦ (derivedPullback h).obj K) e) := rfl

/-- The isomorphism given by the equality of the functors is `derivedPullbackCongr`. -/
theorem eqToIso_derivedPullback_eq_derivedPullbackCongr {X Z : RingedSpace.{u, u}}
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Z))]
    {h₁ h₂ : X ⟶ Z} (e : h₁ = h₂) :
    eqToIso (congrArg (fun h : X ⟶ Z ↦ derivedPullback h) e) = derivedPullbackCongr e := by
  subst e
  ext K
  simp [derivedPullbackCongr_hom_app]

/-- The isomorphism `derivedPullbackModelIso` is compatible with equalities of morphisms. -/
theorem derivedPullbackCongr_hom_app_comp_derivedPullbackModelIso_inv_app {X Z : RingedSpace.{u, u}}
    {h₁ h₂ : X ⟶ Z} (e : h₁ = h₂)
    (K : @DerivedCategory _ _ _ (HasDerivedCategory.standard
      (SheafOfModules.{u} (structureSheafRing Z)))) :
    (@derivedPullbackCongr X Z small small _ _ e).hom.app
        ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj K) ≫
      (derivedPullbackModelIso h₂).inv.app K =
    (derivedPullbackModelIso h₁).inv.app K ≫
      (DCAG.Injectives.grothendieckModelEquiv _).functor.map
        ((@derivedPullbackCongr X Z std std _ _ e).hom.app K) := by
  subst e
  simp only [derivedPullbackCongr_hom_app, eqToHom_refl, Category.id_comp]
  exact (Category.comp_id _).symm.trans (congrArg _
    ((DCAG.Injectives.grothendieckModelEquiv
      (SheafOfModules.{u} (structureSheafRing X))).functor.map_id _).symm)

/-- The isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` is compatible with that of the underived inverse
images, for every choice of the derived categories. -/
theorem derivedPullbackCompIsoCanonical_hom_app_comp_comparison_of_models
    {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing Y))]
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing Z))]
    (W : HomotopyCategory (SheafOfModules.{u} (structureSheafRing Z)) (ComplexShape.up ℤ)) :
    (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).hom.app
      (DerivedCategory.Qh.obj W) ≫
        (derivedPullbackComparison (f ≫ g)).app W =
      (derivedPullback f).map ((derivedPullbackComparison g).app W) ≫
        (derivedPullbackComparison f).app
            (((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ)).obj W) ≫
          DerivedCategory.Qh.map ((DCAG.DerivedPullback.Composition.pullbackOnHomotopyCompIso f
            g).hom.app W) :=
  (Functor.leftDerived_fac_app (derivedPullback (f ≫ g)) (derivedPullbackComparison (f ≫ g))
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Z)) (ComplexShape.up ℤ))
      (derivedPullback g ⋙ derivedPullback f)
      (DCAG.DerivedPullback.Composition.derivedPullbackCompCounit f g (derivedPullback f)
        (derivedPullback g)
        (derivedPullbackComparison f) (derivedPullbackComparison g)) W).trans
    (DCAG.DerivedPullback.Composition.derivedPullbackCompCounit_app f g (derivedPullback f)
      (derivedPullback g)
      (derivedPullbackComparison f) (derivedPullbackComparison g) W)

open DCAG.DerivedPullback.Composition
  (derivedPullbackCompIsoCanonical pullbackOnHomotopyCompIso) in
/-- The isomorphism `derivedPullbackModelIso` is compatible with the isomorphisms
`Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*`. -/
theorem derivedPullbackCompIsoCanonical_comp_derivedPullbackModelIso {X Y Z : RingedSpace.{u, u}}
    (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z)
    (K : @DerivedCategory _ _ _ (HasDerivedCategory.standard
      (SheafOfModules.{u} (structureSheafRing Z)))) :
    (@derivedPullbackCompIsoCanonical _ _ _ f₁ f₂ small small small).hom.app
        ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj K) ≫
      (derivedPullbackModelIso (f₁ ≫ f₂)).inv.app K =
    (@derivedPullback _ _ f₁ small small inferInstance).map
        ((derivedPullbackModelIso f₂).inv.app K) ≫
      (derivedPullbackModelIso f₁).inv.app
        ((@derivedPullback _ _ f₂ std std inferInstance).obj K) ≫
      (DCAG.Injectives.grothendieckModelEquiv _).functor.map
        ((@derivedPullbackCompIsoCanonical _ _ _ f₁ f₂ std std std).hom.app K) :=
  DCAG.CategoryTheory.ModelComparison.comp_comm
    (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing X))).symm
    (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing Y))).symm
    (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing Z))).symm
    (pullbackOnHomotopyCompIso f₁ f₂)
    (@derivedPullbackCompIsoCanonical _ _ _ f₁ f₂ std std std)
    (@derivedPullbackCompIsoCanonical _ _ _ f₁ f₂ small small small)
    (@derivedPullbackComparison _ _ f₁ std std inferInstance)
    (@derivedPullbackComparison _ _ f₂ std std inferInstance)
    (@derivedPullbackComparison _ _ (f₁ ≫ f₂) std std inferInstance)
    (@derivedPullbackComparison _ _ f₁ small small inferInstance)
    (@derivedPullbackComparison _ _ f₂ small small inferInstance)
    (@derivedPullbackComparison _ _ (f₁ ≫ f₂) small small inferInstance)
    (derivedPullbackModelIso f₁) (derivedPullbackModelIso f₂) (derivedPullbackModelIso (f₁ ≫ f₂))
    (@derivedPullbackCompIsoCanonical_hom_app_comp_comparison_of_models
      _ _ _ f₁ f₂ std std std)
    (@derivedPullbackCompIsoCanonical_hom_app_comp_comparison_of_models
      _ _ _ f₁ f₂ small small small)
    (derivedPullbackModelIso_hom_app_comp f₁) (derivedPullbackModelIso_hom_app_comp f₂)
    (derivedPullbackModelIso_hom_app_comp (f₁ ≫ f₂))
    (exists_iso_Qh_isIso_derivedPullbackComparison (f₁ ≫ f₂)) K

/-- The isomorphisms `derivedPullbackModelIso` and `derivedPushforwardModelIso` are compatible with
the counits of the adjunctions between derived inverse and direct image. -/
theorem map_derivedPushforwardModelIso_comp_counit {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (K : @DerivedCategory _ _ _ (HasDerivedCategory.standard
      (SheafOfModules.{u} (structureSheafRing X)))) :
    (@derivedPullback _ _ f small small inferInstance).map
        ((derivedPushforwardModelIso f).hom.app K) ≫
      (@derivedAdjunction _ _ f small small).counit.app
        ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj K) =
    (derivedPullbackModelIso f).inv.app
        ((@derivedPushforward _ _ f std std).obj K) ≫
      (DCAG.Injectives.grothendieckModelEquiv _).functor.map
        ((@derivedAdjunction _ _ f std std).counit.app K) :=
  DCAG.CategoryTheory.ModelComparison.counit_comm
    (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing X))).symm
    (shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing Y))).symm
    (homotopyPullbackPushforwardAdjunction f)
    (@derivedAdjunction _ _ f std std)
    (@derivedAdjunction _ _ f small small)
    (@derivedPullbackComparison _ _ f std std inferInstance)
    (@derivedPullbackComparison _ _ f small small inferInstance)
    (@derivedPushforwardUnit _ _ f std std)
    (@derivedPushforwardUnit _ _ f small small)
    (derivedPullbackModelIso f) (derivedPushforwardModelIso f)
    (@derivedAdjunction_counit_fac _ _ f std std)
    (@derivedAdjunction_counit_fac _ _ f small small)
    (derivedPullbackModelIso_hom_app_comp f)
    (map_derivedPushforwardUnit_comp_derivedPushforwardModelIso_hom_app f)
    (exists_iso_Qh_isIso_derivedPushforwardUnit f) K

section Standard

open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical)

/-- `DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft`, with the transport along the
square taken componentwise. -/
theorem derivedPullbackCompIsoLeft_eq {X' X S' S : RingedSpace.{u, u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g) :
    DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft g' f' f g sq =
      @derivedPullbackCompIsoCanonical _ _ _ f' g std std std ≪≫
        @derivedPullbackCongr X' S std std _ _ sq.symm := by
  exact congrArg (@derivedPullbackCompIsoCanonical _ _ _ f' g std std std ≪≫ ·)
    (@eqToIso_derivedPullback_eq_derivedPullbackCongr.{u, u + 1, u + 1} X' S std std _ _ sq.symm)

end Standard

open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical) in
/-- The derived base change map at the locally small model is invertible where it is at the standard
model. For a commutative square of ringed spaces and `K ∈ D(𝒪_X)`, if the derived base change map
`Lg^*Rf_*K ⟶ Rf'_*L(g')^*K` (`DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap`) is invertible
at the standard model, then so is the base change map of the derived adjunctions at the locally
small model. -/
theorem isIso_baseChangeMap_of_isIso_derivedBaseChangeMap {X' X S' S : RingedSpace.{u, u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g)
    (K : @DerivedCategory _ _ _ (HasDerivedCategory.standard
      (SheafOfModules.{u} (structureSheafRing X))))
    (hK : IsIso (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap g' f' f g sq K)) :
    IsIso (DCAG.CategoryTheory.BaseChange.map
      (@derivedAdjunction _ _ f small small)
      (@derivedAdjunction _ _ f' small small)
      (@derivedPullbackCompIsoCanonical _ _ _ f' g small small small ≪≫
        @derivedPullbackCongr X' S small small _ _ sq.symm)
      (@derivedPullbackCompIsoCanonical _ _ _ g' f small small small)
      ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj K)) := by
  have : IsIso (DCAG.CategoryTheory.BaseChange.map
      (@derivedAdjunction _ _ f std std)
      (@derivedAdjunction _ _ f' std std)
      (@derivedPullbackCompIsoCanonical _ _ _ f' g std std std ≪≫
        @derivedPullbackCongr X' S std std _ _ sq.symm)
      (@derivedPullbackCompIsoCanonical _ _ _ g' f std std std) K) := by
    rw [DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap_eq_map,
      derivedPullbackCompIsoLeft_eq] at hK
    exact hK
  exact DCAG.CategoryTheory.BaseChange.isIso_map_of_factorization_of_comparison
    (@derivedAdjunction _ _ f std std)
    (@derivedAdjunction _ _ f' std std)
    (@derivedAdjunction _ _ f small small)
    (@derivedAdjunction _ _ f' small small)
    (@derivedPullbackCompIsoCanonical _ _ _ f' g std std std ≪≫
      @derivedPullbackCongr X' S std std _ _ sq.symm)
    (@derivedPullbackCompIsoCanonical _ _ _ g' f std std std) _ _
    (derivedPullbackModelIso g).inv (derivedPullbackModelIso g').inv
    (derivedPullbackModelIso f).inv (derivedPullbackModelIso f').inv
    (derivedPushforwardModelIso f).hom (derivedPushforwardModelIso f').hom K
    (map_derivedPushforwardModelIso_comp_counit f) (map_derivedPushforwardModelIso_comp_counit f')
    (derivedPullbackModelIso (g' ≫ f)).inv
    (fun K ↦ DCAG.CategoryTheory.BaseChange.comparison_trans _ _ _ _ _ _ _ _ K
      (derivedPullbackCompIsoCanonical_comp_derivedPullbackModelIso f' g K)
      (derivedPullbackCongr_hom_app_comp_derivedPullbackModelIso_inv_app sq.symm K))
    (fun K ↦ derivedPullbackCompIsoCanonical_comp_derivedPullbackModelIso g' f K)

end DCAG.DerivedModel
