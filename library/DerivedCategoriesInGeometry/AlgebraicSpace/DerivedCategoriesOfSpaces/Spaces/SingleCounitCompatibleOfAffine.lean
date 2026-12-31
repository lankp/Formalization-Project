/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SingleCounitCompatibleOfAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSingleCounitCompatible
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleToposPushforwardSingleUnit

/-!
# The counit of derived pullback and direct image for modules and affine morphisms

## Main results

* `DCAG.DerivedSingleCounit.exists_single_counit_comparison_of_singleUnit`: the statement for
  abstract functors.
* `AlgebraicGeometry.Space.singleCounitCompatible`: the condition `SingleCounitCompatible` holds for
  affine morphisms.

## Implementation notes

The two spellings of the categories of modules are compared by natural transformations. Comparing
the components of differently spelled terms is much slower.

## References

* [Stacks Project, Tag 0FPI](https://stacks.math.columbia.edu/tag/0FPI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.DerivedSingleCounit

variable {A Bc : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
  [Category Bc] [Abelian Bc] [HasDerivedCategory Bc]

/-- The theorem `DCAG.DerivedSingleCounit.exists_single_counit_comparison`, with the map `(w M)[0] ⟶
R(M[0])` given by `DCAG.DerivedFunctor.singleUnit` of a functor `F` equal to `w`. -/
theorem exists_single_counit_comparison_of_singleUnit (F w : A ⥤ Bc) [F.Additive] [w.Additive]
    (hF : F = w) (P mp : Bc ⥤ A) (hP : P.Additive) (hmp : mp.Additive) (adjT : P ⊣ F)
    (adjM : mp ⊣ w) (L : DerivedCategory Bc ⥤ DerivedCategory A)
    (R : DerivedCategory A ⥤ DerivedCategory Bc) (adjD : L ⊣ R)
    (u : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    (cmp : DerivedCategory.Qh ⋙ L ⟶ P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (h0 : ∀ K, L.map (u.app K) ≫ adjD.counit.app (DerivedCategory.Qh.obj K) =
      cmp.app ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map
          ((adjT.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).counit.app K))
    {G : Bc} {M : A} (a : G ⟶ w.obj M) (ha : IsIso ((adjM.homEquiv _ _).symm a))
    (i₁ : (DerivedCategory.singleFunctor Bc 0).obj G ⟶ (DerivedCategory.singleFunctor Bc 0).obj G)
    (hi₁ : i₁ = 𝟙 _)
    (i₂ : R.obj ((DerivedCategory.singleFunctor A 0).obj M) ⟶
      R.obj ((DerivedCategory.singleFunctor A 0).obj M)) (hi₂ : i₂ = 𝟙 _)
    (x : (DerivedCategory.singleFunctor Bc 0).obj G ⟶
      R.obj ((DerivedCategory.singleFunctor A 0).obj M))
    (φ₁ : (DerivedCategory.singleFunctor Bc 0).obj G ⟶
      (DerivedCategory.singleFunctor Bc 0).obj (w.obj M))
    (φ₂ : (DerivedCategory.singleFunctor Bc 0).obj (w.obj M) ⟶
      (DerivedCategory.singleFunctor Bc 0).obj (F.obj M))
    (φ₃ : (DerivedCategory.singleFunctor Bc 0).obj (F.obj M) ⟶
      R.obj ((DerivedCategory.singleFunctor A 0).obj M))
    (hx : x = φ₁ ≫ φ₂ ≫ φ₃)
    (hφ₁ : φ₁ = (DerivedCategory.singleFunctor Bc 0).map a)
    (hφ₂ : φ₂ =
      (Functor.isoWhiskerRight (eqToIso hF) (DerivedCategory.singleFunctor Bc 0)).inv.app M)
    (hφ₃ : φ₃ = (DCAG.DerivedFunctor.singleUnit F R u).app M) :
    ∃ v : DerivedCategory.Q.obj ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G)) ≅
        (DerivedCategory.singleFunctor A 0).obj M,
      L.map (i₁ ≫ x ≫ i₂) ≫ adjD.counit.app ((DerivedCategory.singleFunctor A 0).obj M) =
      L.map ((DerivedCategory.singleFunctorIsoCompQ Bc 0).hom.app G) ≫
        (L.map ((DerivedCategory.quotientCompQhIso Bc).inv.app
            ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G)) ≫
          cmp.app ((HomotopyCategory.quotient Bc (ComplexShape.up ℤ)).obj
            ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G)) ≫
          (DerivedCategory.quotientCompQhIso A).hom.app
            ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              ((HomologicalComplex.single Bc (ComplexShape.up ℤ) 0).obj G))) ≫ v.hom := by
  subst hx hφ₁ hφ₂ hφ₃ hF
  obtain ⟨v, hv⟩ := exists_single_counit_comparison F F rfl P mp hP hmp adjT adjM L R adjD u cmp h0
    rfl u (by simp) a ha i₁ hi₁ i₂ hi₂
  refine ⟨v, ?_⟩
  rw [← hv]
  simp [DCAG.DerivedFunctor.singleUnit]

end DCAG.DerivedSingleCounit

namespace AlgebraicGeometry.Space

attribute [-instance] AlgebraicGeometry.Space.modules_abelian
attribute [local instance] HasDerivedCategory.standard SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- The functor `spaceToToposDerived` maps `a[0]` to `a[0]`. -/
theorem spaceToToposDerived_map_spaceDerivedSingle (Y : AlgebraicSpaces B S hS)
    {G G' : Modules.{u, u} B S hS Y.1 Y.2} (a : G ⟶ G') :
    (spaceToToposDerived Y).map ((spaceDerivedSingle B S hS Y 0).map a) =
      (DerivedCategory.singleFunctor
        (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) 0).map a :=
  rfl

/-- A functor maps `a ≫ b ≫ c` to the composite of the images. The composite `b ≫ c` is given as a
map `t` equal to it. -/
private theorem map_comp_of_eq_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {W X Y Z : C} (a : W ⟶ X) {b : X ⟶ Y} {c : Y ⟶ Z} {t : X ⟶ Z} (h : t = b ≫ c) :
    F.map (a ≫ t) = F.map a ≫ F.map b ≫ F.map c := by
  rw [h, F.map_comp, F.map_comp]

/-- The map `(f_* M)[0] ⟶ Rf_* (M[0])` is the map `DCAG.DerivedFunctor.singleUnit` of the direct
image of modules on the small étale topoi. -/
private theorem modulePushforwardSingleToDerived_eq_singleUnit (f : X ⟶ Y) :
    modulePushforwardSingleToDerived B S hS f =
      (Functor.isoWhiskerRight
        (@eqToIso (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X) ⥤
          SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) _ _ _
          (pushforwardModules_eq_modulePushforward B S hS f))
        (@DerivedCategory.singleFunctor
          (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) _
          (SheafOfModules.instAbelian _) (HasDerivedCategory.standard _) 0)).inv ≫
        @DCAG.DerivedFunctor.singleUnit
          (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) _
          (SheafOfModules.instAbelian _) (HasDerivedCategory.standard _)
          (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) _
          (SheafOfModules.instAbelian _) (HasDerivedCategory.standard _)
          (smallEtaleRingedToposHom B S hS f).pushforwardModules
          (RingedToposHom.pullbackAdjPushforwardModules
            (smallEtaleRingedToposHom B S hS f)).right_adjoint_additive
          (DCAG.Cohomology.DerivedPushforward.derivedPushforward
            (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
            (smallEtaleRingedToposHom B S hS f))
          ((DCAG.Cohomology.DerivedPushforward.pushforwardOnHomotopy
            (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
            (smallEtaleRingedToposHom B S hS f)).totalRightDerivedUnit DerivedCategory.Qh
              (DCAG.Cohomology.DerivedPushforward.sourceQuasiIso
                (smallEtaleRingedTopos B S hS X))) :=
  (modulePushforwardSingleToRightDerived_eq_singleUnit B S hS f _ _).trans
    (DCAG.DerivedFunctor.singleUnit_eqToHom_comp _ _
      (hw₁ := modulePushforward_additive B S hS f)
      (hw₂ := (RingedToposHom.pullbackAdjPushforwardModules
        (smallEtaleRingedToposHom B S hS f)).right_adjoint_additive)
      (pushforwardModules_eq_modulePushforward B S hS f) _ _ _)

/-- Let `f : X ⟶ Y` be affine, `M` a quasi-coherent `𝒪_X`-module and `a : G ⟶ f_* M` a map whose
adjoint `f^* G ⟶ M` is an isomorphism. The composite `Lf^* G ⟶ Lf^* f_* M ≅ Lf^* Rf_* M ⟶ M` is the
map `Lf^* G ⟶ f^* G` followed by an isomorphism. -/
theorem singleCounitCompatible (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom)
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite)
    {G : Modules.{u, u} B S hS Y.1 Y.2} (a : G ⟶ (modulePushforward B S hS f).obj M)
    (ha : IsIso (((modulePullbackAdjunction B S hS f).homEquiv _ _).symm a)) :
    SingleCounitCompatible f hf M hM a := by
  have e := (NatTrans.congr_app (modulePushforwardSingleToDerived_eq_singleUnit f) M).trans
    (NatTrans.comp_app _ _ M)
  unfold SingleCounitCompatible
  refine Exists.elim (@DCAG.DerivedSingleCounit.exists_single_counit_comparison_of_singleUnit
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) _ (SheafOfModules.instAbelian _)
    (HasDerivedCategory.standard _) _ (SheafOfModules.instAbelian _) (HasDerivedCategory.standard _)
    (smallEtaleRingedToposHom B S hS f).pushforwardModules (modulePushforward B S hS f)
    (RingedToposHom.pullbackAdjPushforwardModules
      (smallEtaleRingedToposHom B S hS f)).right_adjoint_additive
    (modulePushforward_additive B S hS f) (pushforwardModules_eq_modulePushforward B S hS f)
    (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules (modulePullback B S hS f)
    (RingedToposHom.pullbackModules_additive (smallEtaleRingedToposHom B S hS f))
    (modulePullback_additive f)
    (RingedToposHom.pullbackAdjPushforwardModules (smallEtaleRingedToposHom B S hS f))
    (modulePullbackAdjunction B S hS f) (smallEtaleDerivedModulePullback B S hS f)
    (DCAG.Cohomology.DerivedPushforward.derivedPushforward (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f))
    (smallEtaleDerivedModuleAdjunction B S hS f) _
    (smallEtaleDerivedModulePullbackComparison B S hS f)
    (smallEtaleDerivedModuleAdjunction_counit_fac B S hS f) G M a ha
    ((singleSpaceToToposIso Y).inv.app G) (singleSpaceToToposIso_inv_app Y G)
    ((derivedPushforwardSpaceToToposIso f).hom.app ((spaceDerivedSingle B S hS X 0).obj M))
    (derivedPushforwardSpaceToToposIso_hom_app f _)
    ((spaceToToposDerived Y).map ((spaceDerivedSingle B S hS Y 0).map a ≫
      (derivedModulePushforwardSingleIsoOfIsAffineHom B S hS f hf M hM).inv)) _ _ _
    (map_comp_of_eq_comp (spaceToToposDerived Y) ((spaceDerivedSingle B S hS Y 0).map a) e)
    (spaceToToposDerived_map_spaceDerivedSingle Y a)
    (spaceToToposDerived_map Y _) (spaceToToposDerived_map Y _))
    (fun v hv => ⟨v, hv⟩)

end AlgebraicGeometry.Space
