/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/SinglePushforwardCounit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.SingleComparisonComposition

/-!
# The derived counit at a single complex

Let `f : X ⟶ Y` be a morphism of ringed spaces and `M` a sheaf of `𝒪_X`-modules. The derived counit
at `M[-d]`, preceded by the comparison `(f_*M)[-d] ⟶ Rf_*(M[-d])`, is the ordinary counit.

## Main definitions

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.singlePushforwardComparison`: the comparison
  `(f_*M)[-d] ⟶ Rf_*(M[-d])`.
* `DCAG.SingleComparison.singleRightComparison`: the comparison for abstract functors.

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.derivedCounit_singlePushforwardComparison`: the
  statement above.
* `DCAG.SingleComparison.singleComparison_counit`: the statement for abstract functors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Category AlgebraicGeometry
open RingedSpaceModuleAdjunction HomologicalComplex
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

/-! ### Abstract functors -/

namespace DCAG.SingleComparison

universe u

section Counit

variable {AY AX KY KX DY DX : Type*} [Category AY] [Category AX] [Category KY] [Category KX]
  [Category DY] [Category DX]
  {HY : AY ⥤ KY} {HX : AX ⥤ KX} {QY : KY ⥤ DY} {QX : KX ⥤ DX}
  {PY : AY ⥤ DY} {PX : AX ⥤ DX}
  (sY : PY ≅ HY ⋙ QY) (sX : PX ≅ HX ⋙ QX)
  {l : AY ⥤ AX} {r : AX ⥤ AY} {kl : KY ⥤ KX} {kr : KX ⥤ KY}
  {L : DY ⥤ DX} {R : DX ⥤ DY}
  (adj0 : l ⊣ r) (adjK : kl ⊣ kr) (adj : L ⊣ R)
  (eL : QY ⋙ L ⟶ kl ⋙ QX) (nR : kr ⋙ QY ⟶ QX ⋙ R)
  (ml : HY ⋙ kl ≅ l ⋙ HX) (mr : HX ⋙ kr ≅ r ⋙ HY)

/-- The comparison `(r M)[-d] ⟶ R(M[-d])` for abstract functors. -/
def singleRightComparison (M : AX) : PY.obj (r.obj M) ⟶ R.obj (PX.obj M) :=
  sY.hom.app (r.obj M) ≫ QY.map (mr.inv.app M) ≫ nR.app (HX.obj M) ≫ R.map (sX.inv.app M)

/-- `singleRightComparison` is the composite of its four factors. -/
theorem singleRightComparison_eq (M : AX) :
    singleRightComparison sY sX nR mr M =
      sY.hom.app (r.obj M) ≫ QY.map (mr.inv.app M) ≫ nR.app (HX.obj M) ≫
        R.map (sX.inv.app M) :=
  rfl

/-- The counit at a single complex for abstract functors: the image under `L` of
`singleRightComparison`, followed by the counit of `L ⊣ R`, is `singleComparison` followed by the
counit of `l ⊣ r`. -/
theorem singleComparison_counit
    (hfac : ∀ K : KX, L.map (nR.app K) ≫ adj.counit.app (QX.obj K) =
      eL.app (kr.obj K) ≫ QX.map (adjK.counit.app K))
    (hcounit : ∀ M : AX, kl.map (mr.inv.app M) ≫ adjK.counit.app (HX.obj M) =
      ml.hom.app (r.obj M) ≫ HX.map (adj0.counit.app M))
    (M : AX) :
    L.map (singleRightComparison sY sX nR mr M) ≫ adj.counit.app (PX.obj M) =
      singleComparison HY QY sY HX QX sX eL ml (r.obj M) ≫ PX.map (adj0.counit.app M) := by
  have h1 : L.map (R.map (sX.inv.app M)) ≫ adj.counit.app (PX.obj M) =
      adj.counit.app (QX.obj (HX.obj M)) ≫ sX.inv.app M := adj.counit.naturality _
  have h2 : L.map (QY.map (mr.inv.app M)) ≫ eL.app (kr.obj (HX.obj M)) =
      eL.app (HY.obj (r.obj M)) ≫ QX.map (kl.map (mr.inv.app M)) := eL.naturality _
  have h3 : QX.map (kl.map (mr.inv.app M)) ≫ QX.map (adjK.counit.app (HX.obj M)) =
      QX.map (ml.hom.app (r.obj M)) ≫ QX.map (HX.map (adj0.counit.app M)) := by
    rw [← QX.map_comp, ← QX.map_comp]
    exact congrArg QX.map (hcounit M)
  have h4 : QX.map (HX.map (adj0.counit.app M)) ≫ sX.inv.app M =
      sX.inv.app (l.obj (r.obj M)) ≫ PX.map (adj0.counit.app M) := sX.inv.naturality _
  simp only [singleRightComparison, singleComparison, Functor.map_comp, Category.assoc]
  rw [h1, reassoc_of% (hfac (HX.obj M)), reassoc_of% h2, reassoc_of% h3, h4]

end Counit

end DCAG.SingleComparison

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

open DerivedCategory

universe u

/-! ### Cochain complexes -/

/-- For an adjunction `G ⊣ F` of additive functors, the counit of the adjunction on complexes at a
single complex is `G(F(M)) ⟶ M` in degree `j`. -/
theorem singleMapHomologicalComplex_counit {A B : Type*} [Category A] [Category B]
    [Preadditive A] [Preadditive B] [HasZeroObject A] [HasZeroObject B]
    {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] (adj : G ⊣ F)
    {ι : Type*} (c : ComplexShape ι) [DecidableEq ι] (j : ι) (M : A) :
    (G.mapHomologicalComplex c).map ((singleMapHomologicalComplex F c j).inv.app M) ≫
        (CategoryTheory.Adjunction.mapHomologicalComplexAdjunction adj c).counit.app
          ((single A c j).obj M) =
      (singleMapHomologicalComplex G c j).hom.app (F.obj M) ≫
        (single A c j).map (adj.counit.app M) := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  by_cases h : i = j
  · subst h
    have hnat : G.map (F.map (singleObjXSelf c i M).inv) ≫
          adj.counit.app (((single A c i).obj M).X i) =
        adj.counit.app M ≫ (singleObjXSelf c i M).inv :=
      adj.counit.naturality (singleObjXSelf c i M).inv
    have hcounit : ((CategoryTheory.Adjunction.mapHomologicalComplexAdjunction adj c).counit.app
        ((single A c i).obj M)).f i = adj.counit.app (((single A c i).obj M).X i) := rfl
    simp only [Functor.comp_obj, comp_f, Functor.mapHomologicalComplex_map_f, hcounit,
      singleMapHomologicalComplex_inv_app_self, singleMapHomologicalComplex_hom_app_self,
      single_map_f_self, Functor.map_comp, Category.assoc, Functor.id_obj]
    simp only [Iso.inv_hom_id_assoc]
    rw [hnat]
  · exact (isZero_single_obj_X c j M i h).eq_of_tgt _ _

/-! ### The homotopy category -/

/-- The inverse of `T.mapHomotopyCategorySingleFunctor n` at `M` is the image under
`HomotopyCategory.quotient` of the inverse of `singleMapHomologicalComplex T _ n` at `M`. -/
theorem mapHomotopyCategorySingleFunctor_inv_app_eq {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    [Abelian C₁] [Abelian C₂] (T : C₁ ⥤ C₂) [T.Additive] (n : ℤ) (M : C₁) :
    (T.mapHomotopyCategorySingleFunctor n).inv.app M =
      (HomotopyCategory.quotient C₂ (ComplexShape.up ℤ)).map
        ((singleMapHomologicalComplex T (ComplexShape.up ℤ) n).inv.app M) := by
  have hhom := mapHomotopyCategorySingleFunctor_hom_app_eq T n M
  have key : (T.mapHomotopyCategorySingleFunctor n).hom.app M ≫
      (HomotopyCategory.quotient C₂ (ComplexShape.up ℤ)).map
        ((singleMapHomologicalComplex T (ComplexShape.up ℤ) n).inv.app M) = 𝟙 _ := by
    rw [hhom]
    exact (((HomotopyCategory.quotient C₂ (ComplexShape.up ℤ)).map_comp _ _).symm.trans
      (congrArg (HomotopyCategory.quotient C₂ (ComplexShape.up ℤ)).map
        (Iso.hom_inv_id_app (singleMapHomologicalComplex T (ComplexShape.up ℤ) n) M))).trans
      ((HomotopyCategory.quotient C₂ (ComplexShape.up ℤ)).map_id _)
  have hiso : (T.mapHomotopyCategorySingleFunctor n).inv.app M =
      CategoryTheory.inv ((T.mapHomotopyCategorySingleFunctor n).hom.app M) :=
    (CategoryTheory.IsIso.Iso.inv_hom ((T.mapHomotopyCategorySingleFunctor n).app M)).symm
  rw [hiso]
  exact CategoryTheory.IsIso.inv_eq_of_hom_inv_id key

variable {X Y : RingedSpace.{u, u}}

/-- The counit of the degreewise adjunction `f^* ⊣ f_*` on the homotopy categories at a single
complex is `f^*f_*M ⟶ M` in its degree. -/
theorem mapHomotopyCategorySingleFunctor_counit (f : X ⟶ Y) (d : ℤ)
    (M : SheafOfModules.{u} (structureSheafRing X)) :
    ((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)).map
          ((Functor.mapHomotopyCategorySingleFunctor (modulePushforward f) d).inv.app M) ≫
        (homotopyPullbackPushforwardAdjunction f).counit.app
          ((HomotopyCategory.singleFunctor
            (SheafOfModules.{u} (structureSheafRing X)) d).obj M) =
      (Functor.mapHomotopyCategorySingleFunctor (modulePullback f) d).hom.app
          ((modulePushforward f).obj M) ≫
        (HomotopyCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) d).map
          ((modulePullbackPushforwardAdjunction f).counit.app M) := by
  have hgen := singleMapHomologicalComplex_counit
    (modulePullbackPushforwardAdjunction f) (ComplexShape.up ℤ) d M
  have h := congrArg
    (HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing X))
      (ComplexShape.up ℤ)).map hgen
  simp only [Functor.map_comp] at h
  rw [mapHomotopyCategorySingleFunctor_hom_app_eq, mapHomotopyCategorySingleFunctor_inv_app_eq]
  exact h

/-! ### The comparison `(f_*M)[-d] ⟶ Rf_*(M[-d])` -/

section

attribute [local instance] HasDerivedCategory.standard

/-- The comparison `(f_*M)[-d] ⟶ Rf_*(M[-d])` for a morphism of ringed spaces. -/
abbrev singlePushforwardComparison
    (f : X ⟶ Y) (M : SheafOfModules.{u} (structureSheafRing X)) (d : ℤ) :
    (singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) d).obj
        ((modulePushforward f).obj M) ⟶
      (derivedPushforward f).obj
        ((singleFunctor (SheafOfModules.{u} (structureSheafRing X)) d).obj M) :=
  DCAG.SingleComparison.singleRightComparison
    (singleFunctorIsoCompQh (SheafOfModules.{u} (structureSheafRing Y)) d)
    (singleFunctorIsoCompQh (SheafOfModules.{u} (structureSheafRing X)) d)
    (derivedPushforwardUnit f)
    (Functor.mapHomotopyCategorySingleFunctor (modulePushforward f) d) M

/-- The comparison `(f_*M)[-d] ⟶ Rf_*(M[-d])` is an isomorphism if `f_* ⟶ Rf_*` is one at the single
complex on `M`. -/
theorem isIso_singlePushforwardComparison (f : X ⟶ Y)
    (M : SheafOfModules.{u} (structureSheafRing X)) (d : ℤ)
    (h : IsIso ((derivedPushforwardUnit f).app
      ((HomotopyCategory.singleFunctor
        (SheafOfModules.{u} (structureSheafRing X)) d).obj M))) :
    IsIso (singlePushforwardComparison f M d) := by
  have := h
  simp only [singlePushforwardComparison, DCAG.SingleComparison.singleRightComparison_eq]
  infer_instance

/-- The derived pullback of `(f_*M)[-d] ⟶ Rf_*(M[-d])` followed by the counit of `Lf^* ⊣ Rf_*` is
`Lf^*((f_*M)[-d]) ⟶ (f^*f_*M)[-d]` followed by the counit `f^*f_*M ⟶ M` in degree `d`. -/
theorem derivedCounit_singlePushforwardComparison (f : X ⟶ Y) (d : ℤ)
    (M : SheafOfModules.{u} (structureSheafRing X)) :
    (derivedPullback f).map (singlePushforwardComparison f M d) ≫
        (derivedAdjunction f).counit.app
          ((singleFunctor (SheafOfModules.{u} (structureSheafRing X)) d).obj M) =
      derivedToOrdinaryPullbackSingle f ((modulePushforward f).obj M) d ≫
        (singleFunctor (SheafOfModules.{u} (structureSheafRing X)) d).map
          ((modulePullbackPushforwardAdjunction f).counit.app M) :=
  DCAG.SingleComparison.singleComparison_counit
    (singleFunctorIsoCompQh (SheafOfModules.{u} (structureSheafRing Y)) d)
    (singleFunctorIsoCompQh (SheafOfModules.{u} (structureSheafRing X)) d)
    (modulePullbackPushforwardAdjunction f)
    (homotopyPullbackPushforwardAdjunction f)
    (derivedAdjunction f)
    (derivedPullbackComparison f)
    (derivedPushforwardUnit f)
    (Functor.mapHomotopyCategorySingleFunctor (modulePullback f) d)
    (Functor.mapHomotopyCategorySingleFunctor (modulePushforward f) d)
    (derivedAdjunction_counit_fac f)
    (mapHomotopyCategorySingleFunctor_counit f d) M

end

end DCAG.AlgebraicGeometry.TopDegreeBaseChange
