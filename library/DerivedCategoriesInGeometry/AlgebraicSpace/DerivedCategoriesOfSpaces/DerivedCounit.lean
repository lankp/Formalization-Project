/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedBaseChangeUnderived
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SingleCounitCompatibleOfAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineFlatBaseChange

/-!
# The derived counit of a flat affine morphism at one quasi-coherent module

Let `g : Y' ⟶ Y` be a flat affine morphism of algebraic spaces and `M` a quasi-coherent
`𝒪_{Y'}`-module.  The counit `g^*g_*M ⟶ M` is an isomorphism if and only if the counit
`Lg^*Rg_*(M[0]) ⟶ M[0]` is one.

## Main results

* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackQComparison_of_isFlat`: for `g` flat, a
  complex of modules computes its own derived pullback.
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedModuleAdjunction_counit_app_single`: from
  the counit of modules to the derived counit.
* `AlgebraicGeometry.Space.isIso_modulePullbackAdjunction_counit_app_of_isIso_derived`: from the
  derived counit to the counit of modules.

## References

* [Stacks Project, Tag 073H](https://stacks.math.columbia.edu/tag/073H)
* [Stacks Project, Tag 0FPI](https://stacks.math.columbia.edu/tag/0FPI)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.Cohomology.DerivedPullbackOfToposHom
  DCAG.Cohomology.DerivedPushforward DCAG.Sheaves.RingedToposModules

universe u

namespace DCAG.DerivedSingleCounit

variable {A Bc : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
  [Category Bc] [Abelian Bc] [HasDerivedCategory Bc]

/-- If the map `F(M)[0] ⟶ R(M[0])` given by `u : F ⟶ R` is an isomorphism, then `u` is an
isomorphism at the complex `M[0]`. -/
theorem isIso_app_single_of_isIso_singleUnit_app (F : A ⥤ Bc) [F.Additive]
    (R : DerivedCategory A ⥤ DerivedCategory Bc)
    (u : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    (M : A) (hu : IsIso ((DCAG.DerivedFunctor.singleUnit F R u).app M)) :
    IsIso (u.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M))) := by
  have h : (DCAG.DerivedFunctor.singleUnit F R u).app M =
      (DCAG.DerivedFunctor.mapSingleQhIso F 0).inv.app M ≫
        u.app ((HomotopyCategory.singleFunctor A 0).obj M) ≫
          R.map ((DerivedCategory.singleFunctorIsoCompQh A 0).inv.app M) := by
    simp [DCAG.DerivedFunctor.singleUnit]
  rw [h] at hu
  have h₁ : IsIso ((DCAG.DerivedFunctor.mapSingleQhIso F 0).inv.app M) :=
    ((DCAG.DerivedFunctor.mapSingleQhIso F 0).app M).isIso_inv
  have h₂ : IsIso (R.map ((DerivedCategory.singleFunctorIsoCompQh A 0).inv.app M)) :=
    (R.mapIso ((DerivedCategory.singleFunctorIsoCompQh A 0).app M)).isIso_inv
  have h₃ := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h₁ hu
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h₂ h₃

omit [HasDerivedCategory Bc] in
/-- Let `P` and `mp` be left adjoint to `F`. If the counit `P(F(M[0])) ⟶ M[0]` on complexes is an
isomorphism in the derived category, then the counit `mp(F(M)) ⟶ M` is an isomorphism. -/
theorem isIso_counit_app_of_isIso_Q_map_counit_app (F : A ⥤ Bc) [F.Additive] (P mp : Bc ⥤ A)
    [P.Additive] [mp.Additive] (adjT : P ⊣ F) (adjM : mp ⊣ F) (M : A)
    (h : IsIso (DerivedCategory.Q.map
      ((NatTrans.mapHomologicalComplex adjT.counit (ComplexShape.up ℤ)).app
        ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M)))) :
    IsIso (adjM.counit.app M) := by
  have h₁ : IsIso (DerivedCategory.Q.map ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).map (𝟙 (F.obj M)) ≫
        (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app M) ≫
      (NatTrans.mapHomologicalComplex adjT.counit (ComplexShape.up ℤ)).app
        ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M))) := by
    rw [Functor.map_comp]
    exact IsIso.comp_isIso' inferInstance h
  rw [complex_counit_comp F P mp adjT adjM (𝟙 (F.obj M)), Adjunction.homEquiv_counit,
    CategoryTheory.Functor.map_id, Category.id_comp, Functor.map_comp, Functor.map_comp] at h₁
  have h₂ : IsIso (DerivedCategory.Q.map ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).map
      (adjM.counit.app M))) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance
      (@IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance h₁)
  have h₃ : IsIso ((DerivedCategory.singleFunctor A 0).map (adjM.counit.app M)) :=
    (NatIso.isIso_map_iff (DerivedCategory.singleFunctorIsoCompQ A 0) _).2 h₂
  exact isIso_of_reflects_iso _ (DerivedCategory.singleFunctor A 0)

/-- Let `L ⊣ R` be a derived adjunction, with unit `u : F ⟶ R` of the right derived functor and
comparison `cmp : L ⟶ P`, whose counit is compatible with that of the degreewise adjunction `P ⊣ F`:
this is the identity `h0`, proved for the derived adjunction of ringed topoi in
`DCAG.Cohomology.DerivedPullbackOfToposHom.derivedAdjunction_counit_fac` ([Stacks, Tag 0FPI]).  Let
`mp ⊣ w` be a second degreewise adjunction with `F = w`.  If `cmp`, the map `φ : F(M)[0] ⟶ R(M[0])`
given by `u` and the derived counit `L(R(M[0])) ⟶ M[0]` are isomorphisms, so is the counit `mp(w(M))
⟶ M`. -/
theorem isIso_counit_app_of_isIso_derivedCounit_app (F w : A ⥤ Bc) [F.Additive] [w.Additive]
    (hF : F = w) (P mp : Bc ⥤ A) (hP : P.Additive) (hmp : mp.Additive) (adjT : P ⊣ F)
    (adjM : mp ⊣ w) (L : DerivedCategory Bc ⥤ DerivedCategory A)
    (R : DerivedCategory A ⥤ DerivedCategory Bc) (adjD : L ⊣ R)
    (u : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    (cmp : DerivedCategory.Qh ⋙ L ⟶ P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (h0 : ∀ K, L.map (u.app K) ≫ adjD.counit.app (DerivedCategory.Qh.obj K) =
      cmp.app ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map
          ((adjT.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).counit.app K))
    (M : A) (φ : (DerivedCategory.singleFunctor Bc 0).obj (F.obj M) ⟶
      R.obj ((DerivedCategory.singleFunctor A 0).obj M))
    (hφ : φ = (DCAG.DerivedFunctor.singleUnit F R u).app M) (hu : IsIso φ)
    (hcmp : ∀ K, IsIso (cmp.app K))
    (hc : IsIso (adjD.counit.app ((DerivedCategory.singleFunctor A 0).obj M))) :
    IsIso (adjM.counit.app M) := by
  subst hF hφ
  have hu' := isIso_app_single_of_isIso_singleUnit_app F R u M hu
  have hc' : IsIso (adjD.counit.app (DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M)))) :=
    (NatTrans.isIso_app_iff_of_iso adjD.counit
      ((DerivedCategory.singleFunctorIsoCompQ A 0).app M ≪≫
        ((DerivedCategory.quotientCompQhIso A).symm.app _))).1 hc
  have h₁ := IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ L (u.app _) hu') hc'
  rw [h0] at h₁
  have h₂ : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
      ((NatTrans.mapHomologicalComplex adjT.counit (ComplexShape.up ℤ)).app
        ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M)))) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (hcmp _) h₁
  exact isIso_counit_app_of_isIso_Q_map_counit_app F P mp adjT adjM M
    ((NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso A) _).1 h₂)

end DCAG.DerivedSingleCounit

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y' Y : AlgebraicSpaces B S hS} (g : Y' ⟶ Y)

/-- For a flat morphism `g` of algebraic spaces, the comparison `Lg^* ⟶ g^*` on homotopy categories
of the derived with the degreewise pullback is an isomorphism. -/
theorem isIso_smallEtaleDerivedModulePullbackComparison_app_of_isFlat (hfl : IsFlat B S hS g.hom)
    (K : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
      (ComplexShape.up ℤ)) :
    IsIso ((smallEtaleDerivedModulePullbackComparison B S hS g).app K) := by
  let F := DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
    (X := smallEtaleRingedTopos B S hS Y') (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposHom B S hS g).toModulesHom
  let G' : type_of% F := modulePullback B S hS g
  have h₁ : PreservesFiniteLimits G' :=
    preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS g hfl
  have h₂ : PreservesFiniteLimits F :=
    ⟨fun J _ _ ↦
      have := h₁.preservesFiniteLimits J
      preservesLimitsOfShape_of_natIso
        (show G' ≅ F from (pullbackModulesIsoModulePullback B S hS g).symm)⟩
  exact isIso_derivedPullbackComparison_app (smallEtaleRingedToposHom B S hS g) ⊤
    (hasResolutions_top (Y := smallEtaleRingedTopos B S hS Y))
    (pullbackInvertsQuasiIso_top (smallEtaleRingedToposHom B S hS g)) K trivial

/-- For a flat morphism `g` of algebraic spaces, the comparison `Lg^*G ⟶ g^*G` of the derived with
the degreewise pullback is an isomorphism at every complex `G` of modules.  For an étale morphism
this is AxiomMath's `isIso_smallEtaleDerivedPullbackQComparison_of_isEtale`. -/
theorem isIso_smallEtaleDerivedPullbackQComparison_of_isFlat (hfl : IsFlat B S hS g.hom)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ) :
    IsIso (smallEtaleDerivedPullbackQComparison g G) := by
  rw [smallEtaleDerivedPullbackQComparison.eq_1]
  exact IsIso.comp_isIso' (Functor.map_isIso _ _) (IsIso.comp_isIso'
    (isIso_smallEtaleDerivedModulePullbackComparison_app_of_isFlat g hfl _)
    (Iso.isIso_hom ((DerivedCategory.quotientCompQhIso _).app _)))

/-- Let `g : Y' ⟶ Y` be a flat affine morphism of algebraic spaces and `M` a quasi-coherent
`𝒪_{Y'}`-module at which the counit `g^*g_*M ⟶ M` is an isomorphism.  Then the counit
`Lg^*Rg_*(M[0]) ⟶ M[0]` is an isomorphism.  The comparison of the two counits is AxiomMath's
`AlgebraicGeometry.Space.singleCounitCompatible` (Stacks 0FPI in degree `0`). -/
theorem isIso_smallEtaleDerivedModuleAdjunction_counit_app_single
    (hfl : IsFlat B S hS g.hom) (haff : IsAffineHom B S hS g.hom)
    (M : Space.Modules.{u, u} B S hS Y'.1 Y'.2) (hM : M.IsQuasicoherentOnSite)
    (h : IsIso ((modulePullbackAdjunction B S hS g).counit.app M)) :
    IsIso ((smallEtaleDerivedModuleAdjunction B S hS g).counit.app
      ((spaceToToposDerived Y').obj ((spaceDerivedSingle B S hS Y' 0).obj M))) := by
  obtain ⟨v, hv⟩ := singleCounitCompatible g haff M hM (𝟙 _) (by
    rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
    exact h)
  have hq := isIso_smallEtaleDerivedPullbackQComparison_of_isFlat g hfl
    ((HomologicalComplex.single (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
      (ComplexShape.up ℤ) 0).obj ((spaceToToposModules Y).obj ((modulePushforward B S hS g).obj M)))
  have hr := IsIso.comp_isIso' (Functor.map_isIso (smallEtaleDerivedModulePullback B S hS g)
    ((DerivedCategory.singleFunctorIsoCompQ
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) 0).hom.app
        ((spaceToToposModules Y).obj ((modulePushforward B S hS g).obj M))))
    (IsIso.comp_isIso' hq v.isIso_hom)
  rw [← hv] at hr
  refine @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ ?_ hr
  refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
  exact IsIso.comp_isIso' (NatIso.inv_app_isIso _ _) (IsIso.comp_isIso'
    (@Functor.map_isIso _ _ _ _ _ _ _ _ (IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ _ _
      (IsIso.id _)) (Iso.isIso_inv _))) (NatIso.hom_app_isIso _ _))

/-- For a morphism `g` of algebraic spaces, the map `(g_*M)[0] ⟶ Rg_*(M[0])` is the one given by the
unit of the right derived functor `Rg_*`. -/
theorem modulePushforwardSingleToDerived_eq_singleUnit :
    modulePushforwardSingleToDerived B S hS g =
      (Functor.isoWhiskerRight
        (@eqToIso (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y') ⥤
          SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) _ _ _
          (pushforwardModules_eq_modulePushforward B S hS g))
        (@DerivedCategory.singleFunctor
          (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) _
          (SheafOfModules.instAbelian _) (HasDerivedCategory.standard _) 0)).inv ≫
        @DCAG.DerivedFunctor.singleUnit
          (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y')) _
          (SheafOfModules.instAbelian _) (HasDerivedCategory.standard _)
          (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) _
          (SheafOfModules.instAbelian _) (HasDerivedCategory.standard _)
          (smallEtaleRingedToposHom B S hS g).pushforwardModules
          (RingedToposHom.pullbackAdjPushforwardModules
            (smallEtaleRingedToposHom B S hS g)).right_adjoint_additive
          (DCAG.Cohomology.DerivedPushforward.derivedPushforward
            (X := smallEtaleRingedTopos B S hS Y') (Y := smallEtaleRingedTopos B S hS Y)
            (smallEtaleRingedToposHom B S hS g))
          ((DCAG.Cohomology.DerivedPushforward.pushforwardOnHomotopy
            (X := smallEtaleRingedTopos B S hS Y') (Y := smallEtaleRingedTopos B S hS Y)
            (smallEtaleRingedToposHom B S hS g)).totalRightDerivedUnit DerivedCategory.Qh
              (DCAG.Cohomology.DerivedPushforward.moduleQuasiIso
                (smallEtaleRingedTopos B S hS Y'))) :=
  (modulePushforwardSingleToRightDerived_eq_singleUnit B S hS g _ _).trans
    (DCAG.DerivedFunctor.singleUnit_eqToHom_comp _ _
      (hw₁ := modulePushforward_additive B S hS g)
      (hw₂ := (RingedToposHom.pullbackAdjPushforwardModules
        (smallEtaleRingedToposHom B S hS g)).right_adjoint_additive)
      (pushforwardModules_eq_modulePushforward B S hS g) _ _ _)

/-- Let `g : Y' ⟶ Y` be a flat affine morphism of algebraic spaces and `M` a quasi-coherent
`𝒪_{Y'}`-module.  If the derived counit `Lg^*Rg_*(M[0]) ⟶ M[0]` is an isomorphism, so is
`g^*g_*M ⟶ M`: `Lg^*` and `Rg_*` are computed degreewise on `g_*M` and `M`, and the two counits
correspond ([Stacks, Tag 0FPI]; AxiomMath's `smallEtaleDerivedModuleAdjunction_counit_fac`).  That
`(g_*M)[0]` is `Rg_*(M[0])` is AxiomMath's `derivedModulePushforwardSingleIsoOfIsAffineHom`
([Stacks, Tag 073H]). -/
theorem isIso_modulePullbackAdjunction_counit_app_of_isIso_derived
    (hfl : IsFlat B S hS g.hom) (haff : IsAffineHom B S hS g.hom)
    (M : Space.Modules.{u, u} B S hS Y'.1 Y'.2) (hM : M.IsQuasicoherentOnSite)
    (h : IsIso ((smallEtaleDerivedModuleAdjunction B S hS g).counit.app
      ((spaceToToposDerived Y').obj ((spaceDerivedSingle B S hS Y' 0).obj M)))) :
    IsIso ((modulePullbackAdjunction B S hS g).counit.app M) := by
  have e₀ : (derivedModulePushforwardSingleIsoOfIsAffineHom B S hS g haff M hM).inv =
      (modulePushforwardSingleToDerived B S hS g).app M := rfl
  have e₂ := (NatTrans.congr_app
    (modulePushforwardSingleToDerived_eq_singleUnit g) M).trans (NatTrans.comp_app _ _ M)
  have hx := (spaceToToposDerived Y).map_isIso
    (derivedModulePushforwardSingleIsoOfIsAffineHom B S hS g haff M hM).inv
  have e₃ := (congrArg (spaceToToposDerived Y).map (e₀.trans e₂)).trans
    ((spaceToToposDerived Y).map_comp _ _)
  have hφ := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
    (@Functor.map_isIso _ _ _ _ _ _ (spaceToToposDerived Y) _ (NatIso.inv_app_isIso _ _))
    (e₃ ▸ hx)
  exact @DCAG.DerivedSingleCounit.isIso_counit_app_of_isIso_derivedCounit_app
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y'))
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) _ (SheafOfModules.instAbelian _)
    (HasDerivedCategory.standard _) _ (SheafOfModules.instAbelian _) (HasDerivedCategory.standard _)
    (smallEtaleRingedToposHom B S hS g).pushforwardModules (modulePushforward B S hS g)
    (RingedToposHom.pullbackAdjPushforwardModules
      (smallEtaleRingedToposHom B S hS g)).right_adjoint_additive
    (modulePushforward_additive B S hS g) (pushforwardModules_eq_modulePushforward B S hS g)
    (smallEtaleRingedToposHom B S hS g).toModulesHom.pullbackModules (modulePullback B S hS g)
    (RingedToposHom.pullbackModules_additive (smallEtaleRingedToposHom B S hS g))
    (modulePullback_additive g)
    (RingedToposHom.pullbackAdjPushforwardModules (smallEtaleRingedToposHom B S hS g))
    (modulePullbackAdjunction B S hS g) (smallEtaleDerivedModulePullback B S hS g)
    (derivedPushforward (X := smallEtaleRingedTopos B S hS Y')
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS g))
    (smallEtaleDerivedModuleAdjunction B S hS g) _
    (smallEtaleDerivedModulePullbackComparison B S hS g)
    (smallEtaleDerivedModuleAdjunction_counit_fac B S hS g) M _ (spaceToToposDerived_map Y _) hφ
    (isIso_smallEtaleDerivedModulePullbackComparison_app_of_isFlat g hfl) h

end AlgebraicGeometry.Space
