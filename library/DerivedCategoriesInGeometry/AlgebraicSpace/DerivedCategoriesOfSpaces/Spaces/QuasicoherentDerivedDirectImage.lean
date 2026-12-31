/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedModulePullbacksExistence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackKFlat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforward
public import Preliminaries.CohomologyOnSites.DerivedPushforward.CompositesOfLeftDerivedFunctors
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor

/-!
# The derived direct image on `D_QCoh` of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S`.  The derived direct image
`Rf_* : D(𝒪_X) ⥤ D(𝒪_Y)` is exact.  If `f` is quasi-compact and quasi-separated, it restricts to an
exact functor `D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`.

## Main definitions

* `AlgebraicGeometry.Space.derivedModulePushforward`: `Rf_*`
* `AlgebraicGeometry.Space.derivedModulePushforwardUnit`: its unit as a right derived functor
* `AlgebraicGeometry.Space.quasicoherentDerivedPushforward`: `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`

## Main results

* `AlgebraicGeometry.Space.isRightDerivedFunctor_derivedModulePushforward`
* `AlgebraicGeometry.Space.nonempty_derivedPushforward_obj_iso_of_isKInjective`
* `AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`

## References

* [Stacks Project, Tag 08FA](https://stacks.math.columbia.edu/tag/08FA)
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward (derivedPushforward pushforwardOnHomotopy)

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS}

/-- A right derived functor of `F`, at a K-injective complex `I`, is represented by $F(I)$. -/
private theorem nonempty_obj_iso_of_isRightDerivedFunctor {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (F : A ⥤ C)
    [F.Additive] (R : DerivedCategory A ⥤ DerivedCategory C)
    (β : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor β (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hres : ∀ K : CochainComplex A ℤ, ∃ (J : CochainComplex A ℤ) (q : K ⟶ J),
      J.IsKInjective ∧ QuasiIso q) (I : CochainComplex A ℤ) (hI : I.IsKInjective) :
    Nonempty (R.obj (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
  have := CategoryTheory.Functor.isIso_app_quotient_obj_of_isKInjective F R β hres I hI
  exact ⟨R.mapIso ((DerivedCategory.quotientCompQhIso _).app I).symm ≪≫
    (asIso (β.app ((HomotopyCategory.quotient _ _).obj I))).symm ≪≫
    DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app I) ≪≫
    (DerivedCategory.quotientCompQhIso _).app _⟩

/-- For a K-injective complex `I`, the derived direct image `Rf_* I` is represented by `f_* I`. -/
public theorem nonempty_derivedPushforward_obj_iso_of_isKInjective (f : X ⟶ Y)
    (I : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) (hI : I.IsKInjective) :
    Nonempty ((derivedPushforward (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)).obj
        (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj (((RingedToposHom.pushforwardModules
        (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
        (smallEtaleRingedToposHom B S hS f)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)) :=
  nonempty_obj_iso_of_isRightDerivedFunctor
    (RingedToposHom.pushforwardModules (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f))
    (derivedPushforward (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f))
    (Functor.totalRightDerivedUnit _ _ _)
    (exists_quasiIso_isKInjective_modules B S hS X.1 X.2) I hI

end AlgebraicGeometry.Space

end

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward (derivedPushforward pushforwardOnHomotopy)

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS}

/-- The derived direct image `Rf_* : D(𝒪_X) ⥤ D(𝒪_Y)` of a morphism `f : X ⟶ Y` of algebraic spaces.
-/
abbrev derivedModulePushforward (f : X ⟶ Y) :
    DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) :=
  derivedPushforward (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

/-- The direct image along `f` and that along its morphism of small étale ringed topoi give the same
functor to the derived category. -/
theorem mapHomotopyCategory_modulePushforward_comp_Qh_eq (f : X ⟶ Y) :
    (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      (DerivedCategory.Qh (C := Modules.{u, u} B S hS Y.1 Y.2)) =
    (pushforwardOnHomotopy (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f) :
        HomotopyCategory (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ) ⥤
          DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) := by
  have key : ∀ (G : Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2)
      (_ : RingedToposHom.pushforwardModules (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f) = G)
      [G.Additive],
      G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (DerivedCategory.Qh (C := Modules.{u, u} B S hS Y.1 Y.2)) =
      (pushforwardOnHomotopy (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f) :
          HomotopyCategory (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ) ⥤
            DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) := by
    rintro G rfl _
    rfl
  exact key _ (pushforwardModules_eq_modulePushforward B S hS f)

/-- A right derived functor of `F'` is one of an equal functor `F`. -/
theorem isRightDerivedFunctor_eqToHom_comp {K D H : Type*} [Category K] [Category D] [Category H]
    {F F' : K ⥤ H}
    (h : F = F') {L : K ⥤ D} {RF : D ⥤ H} (α : F' ⟶ L ⋙ RF) (W : MorphismProperty K)
    [L.IsLocalization W] [RF.IsRightDerivedFunctor α W] :
    RF.IsRightDerivedFunctor (eqToHom h ≫ α) W := by
  subst h
  simpa using (inferInstance : RF.IsRightDerivedFunctor α W)

/-- The unit `f_* K ⟶ Rf_* K` of the derived direct image. -/
noncomputable def derivedModulePushforwardUnit (f : X ⟶ Y) :
    (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ derivedModulePushforward B S hS f :=
  eqToHom (mapHomotopyCategory_modulePushforward_comp_Qh_eq B S hS f) ≫
    (pushforwardOnHomotopy (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Y)
          (smallEtaleRingedToposHom B S hS f)).totalRightDerivedUnit
          DerivedCategory.Qh
          (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
            (ComplexShape.up ℤ))

/-- The functor `Rf_*` is a right derived functor of the direct image of modules. -/
instance isRightDerivedFunctor_derivedModulePushforward (f : X ⟶ Y) :
    (derivedModulePushforward B S hS f).IsRightDerivedFunctor
      (derivedModulePushforwardUnit B S hS f)
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) :=
  @isRightDerivedFunctor_eqToHom_comp _ _ _ _ _ _ _ _
    (mapHomotopyCategory_modulePushforward_comp_Qh_eq B S hS f) _ _ _ _ _
    (inferInstance : (derivedPushforward (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Y)
          (smallEtaleRingedToposHom B S hS f)).IsRightDerivedFunctor
      ((pushforwardOnHomotopy (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Y)
          (smallEtaleRingedToposHom B S hS f)).totalRightDerivedUnit
          DerivedCategory.Qh
          (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
            (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
            (ComplexShape.up ℤ)))
/-- The shift structure of `Rf_*`. -/
instance derivedModulePushforward_commShift (f : X ⟶ Y) :
    (derivedModulePushforward B S hS f).CommShift ℤ :=
  (inferInstance : (derivedPushforward (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)).CommShift ℤ)

/-- The functor `Rf_*` is exact. -/
instance derivedModulePushforward_isTriangulated (f : X ⟶ Y) :
    (derivedModulePushforward B S hS f).IsTriangulated :=
  DCAG.Injectives.rightDerivedFunctor_isTriangulated
    (RingedToposHom.pushforwardModules (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)) _
    (Functor.totalRightDerivedUnit _ _ _)

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces.  Then
`Rf_*` takes `D_QCoh(𝒪_X)` to `D_QCoh(𝒪_Y)`. -/
@[stacks 08FA "part (1)"]
theorem qcohDerived_derivedModulePushforward_obj (f : X ⟶ Y) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : QcohDerived B S hS X E) :
    QcohDerived B S hS Y ((derivedModulePushforward B S hS f).obj E) :=
  @qcohDerived_obj_of_isKInjective_iso B S hS X Y f hfqc hfqs
    (RingedToposHom.pushforwardModules (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f))
    (pushforwardModules_eq_modulePushforward B S hS f)
    (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _
      (additive_smallEtaleRingedToposHom_pushforwardModules B S hS f)) _
    (fun I hI ↦ nonempty_derivedPushforward_obj_iso_of_isKInjective B S hS f I hI) E hE

/-- The functor `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` of a quasi-compact and quasi-separated morphism
of algebraic spaces. -/
def quasicoherentDerivedPushforward (f : X ⟶ Y) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) :
    QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 ⥤
      QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ derivedModulePushforward B S hS f)
    (fun E ↦ qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs E.obj E.property)

/-- The functor `Rf_*` on `D_QCoh` is the restriction of `Rf_* : D(𝒪_X) ⥤ D(𝒪_Y)`. -/
def quasicoherentDerivedPushforwardCompιIso (f : X ⟶ Y) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) :
    quasicoherentDerivedPushforward B S hS f hfqc hfqs ⋙ ObjectProperty.ι _ ≅
      ObjectProperty.ι _ ⋙ derivedModulePushforward B S hS f :=
  ObjectProperty.liftCompιIso _ _ _

/-- The functor `Rf_*` on `D_QCoh` commutes with shifts. -/
instance commShift_quasicoherentDerivedPushforward (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) :
    (quasicoherentDerivedPushforward B S hS f hfqc hfqs).CommShift ℤ :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).CommShift ℤ)

/-- The functor `Rf_*` on `D_QCoh` is exact. -/
instance isTriangulated_quasicoherentDerivedPushforward (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) :
    (quasicoherentDerivedPushforward B S hS f hfqc hfqs).IsTriangulated :=
  inferInstanceAs (ObjectProperty.lift _ _ _).IsTriangulated

end AlgebraicGeometry.Space
