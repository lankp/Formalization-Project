/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/SingleBaseChangeStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import SchemeTheory.LimitsOfSchemes.SingleComparisonSquare
public import SchemeTheory.LimitsOfSchemes.SinglePushforwardCounit
public import SchemeTheory.LimitsOfSchemes.TopDegreeTensorNaturality
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The derived base-change map at the structure sheaf

For a commutative square of ringed spaces, the derived base-change map of the structure sheaf in
degree zero is the ordinary comparison, and so is an isomorphism if the maps it is made of are.

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.derivedBaseChangeMap_singleUnit_eq_of`: the
  comparison.
* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.isIso_derivedBaseChangeMap_singleUnit_of`: the
  isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Category AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical)
open DCAG.Cohomology.DerivedBaseChange (derivedPullbackCompIsoLeft)

universe u

namespace DCAG.SingleComparison

/-- The equality of a six-fold and a four-fold composite in a category from six equations. -/
theorem mainChain {C : Type*} [Category C]
    {P Q Bq₁ Bq Dq R E Bp V N B₁ B₂ S₄ T₁ T₂ : C}
    (p : P ⟶ Q) (a1 : Q ⟶ Bq₁) (a2 : Bq₁ ⟶ Bq) (a3 : Bq ⟶ Dq) (nu1 : Dq ⟶ R) (nu2 : R ⟶ E)
    (aa : P ⟶ Bp) (u : Bp ⟶ Bq) (v : Bp ⟶ V) (s1 : V ⟶ Dq) (n1 : V ⟶ N) (s2 : N ⟶ R)
    (b1 : P ⟶ B₁) (b2 : B₁ ⟶ B₂) (s3 : B₂ ⟶ N) (s4 : B₂ ⟶ S₄) (s5' : S₄ ⟶ E)
    (t1 : B₁ ⟶ T₁) (t2 : T₁ ⟶ T₂) (s5 : T₂ ⟶ E)
    (h1 : p ≫ a1 ≫ a2 = aa ≫ u)
    (h2 : u ≫ a3 = v ≫ s1)
    (h3 : s1 ≫ nu1 = n1 ≫ s2)
    (h4 : aa ≫ v ≫ n1 = b1 ≫ b2 ≫ s3)
    (h5 : s3 ≫ s2 ≫ nu2 = s4 ≫ s5')
    (h6 : t1 ≫ t2 ≫ s5 = b2 ≫ s4 ≫ s5') :
    p ≫ (a1 ≫ a2 ≫ a3) ≫ nu1 ≫ nu2 = b1 ≫ t1 ≫ t2 ≫ s5 := by
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, h5, ← h6]

/-- The transpose of a three-fold composite whose last factor is in the image of the right
adjoint. -/
theorem transpose_three {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) {A B : C} {Y Z : D} (x : A ⟶ B) (y : B ⟶ R.obj Y) (z : Y ⟶ Z)
    {t : L.obj B ⟶ Y} (hy : (adj.homEquiv B Y).symm y = t) :
    (adj.homEquiv A Z).symm (x ≫ y ≫ R.map z) = L.map x ≫ t ≫ z := by
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm, hy]

/-- The transpose of a three-fold composite, with the first two factors outside. -/
theorem transpose_two {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) {A B B' : C} {Z : D} (x : A ⟶ B) (y : B ⟶ B') (w : B' ⟶ R.obj Z)
    {t : L.obj B' ⟶ Z} (hw : (adj.homEquiv B' Z).symm w = t) :
    (adj.homEquiv A Z).symm (x ≫ y ≫ w) = L.map x ≫ L.map y ≫ t := by
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm, hw]

/-- A functor preserves a three-fold composite. -/
theorem map_comp_three {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A B B' B'' : C}
    (a : A ⟶ B) (b : B ⟶ B') (c : B' ⟶ B'') :
    F.map (a ≫ b ≫ c) = F.map a ≫ F.map b ≫ F.map c := by
  rw [F.map_comp, F.map_comp]

end DCAG.SingleComparison

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

open _root_.DerivedCategory

variable {X' X S' S : RingedSpace.{u, u}} (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] DCAG.SheafOfModules.coefficientSheafification
  DCAG.SheafOfModules.coefficientLocallyBijective

/-- `DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft` is the composition isomorphism
followed by the transport along the equality of the two composites. -/
theorem derivedPullbackCompIsoLeft_eq (w : g' ≫ f = f' ≫ g) :
    derivedPullbackCompIsoLeft f' g' g f w.symm =
      derivedPullbackCompIsoCanonical g' f ≪≫
        eqToIso (congrArg (fun k : X' ⟶ S ↦ derivedPullback k) w) := rfl

/-- The naturality of a composite of two natural comparisons. -/
theorem compChain {C : Type*} [Category C] {P Q R T U V : C}
    (p : P ⟶ Q) (d1' : Q ⟶ R) (ci' : R ⟶ T) (d1 : P ⟶ U) (mid : U ⟶ R) (ci : U ⟶ V) (u : V ⟶ T)
    (hn1 : p ≫ d1' = d1 ≫ mid) (hn2 : mid ≫ ci' = ci ≫ u) :
    p ≫ d1' ≫ ci' = (d1 ≫ ci) ≫ u := by
  rw [← Category.assoc, hn1, Category.assoc, hn2, Category.assoc]

/-- The comparison for a single complex along the equality of the two composites of a square. -/
theorem derivedToOrdinaryPullbackSingle_congrLeft (w : g' ≫ f = f' ≫ g)
    (M : SheafOfModules.{u} (structureSheafRing S)) (d : ℤ) :
    (derivedPullbackCompIsoLeft f' g' g f w.symm).hom.app
          ((DerivedCategory.singleFunctor
            (SheafOfModules.{u} (structureSheafRing S)) d).obj M) ≫
        derivedToOrdinaryPullbackSingle (f' ≫ g) M d =
      (derivedPullbackCompIsoCanonical g' f).hom.app
          ((DerivedCategory.singleFunctor
            (SheafOfModules.{u} (structureSheafRing S)) d).obj M) ≫
        derivedToOrdinaryPullbackSingle (g' ≫ f) M d ≫
          (DerivedCategory.singleFunctor
            (SheafOfModules.{u} (structureSheafRing X')) d).map
            ((eqToHom (congrArg (fun k : X' ⟶ S ↦ modulePullback k) w)).app M) :=
  derivedToOrdinaryPullbackSingle_congrOf w (derivedPullbackCompIsoCanonical g' f)
    (derivedPullbackCompIsoLeft f' g' g f w.symm) (derivedPullbackCompIsoLeft_eq g' f' f g w) M d

/-- The comparison for a single complex around the square. -/
theorem derivedToOrdinaryPullbackSingle_squareLeft (w : g' ≫ f = f' ≫ g)
    (M : SheafOfModules.{u} (structureSheafRing S)) (d : ℤ) :
    ((derivedPullbackCompIsoLeft f' g' g f w.symm).hom.app
            ((DerivedCategory.singleFunctor
              (SheafOfModules.{u} (structureSheafRing S)) d).obj M) ≫
          (derivedPullbackCompIsoCanonical f' g).inv.app
            ((DerivedCategory.singleFunctor
              (SheafOfModules.{u} (structureSheafRing S)) d).obj M)) ≫
        (derivedPullback f').map (derivedToOrdinaryPullbackSingle g M d) ≫
        derivedToOrdinaryPullbackSingle f' ((modulePullback g).obj M) d =
      (derivedPullback g').map (derivedToOrdinaryPullbackSingle f M d) ≫
        derivedToOrdinaryPullbackSingle g' ((modulePullback f).obj M) d ≫
        (DerivedCategory.singleFunctor
            (SheafOfModules.{u} (structureSheafRing X')) d).map
          ((modulePullbackSquareIso g' f' f g w).hom.app M) := by
  have hs : (DerivedCategory.singleFunctor
          (SheafOfModules.{u} (structureSheafRing X')) d).map
        ((modulePullbackSquareIso g' f' f g w).hom.app M) =
      (DerivedCategory.singleFunctor
            (SheafOfModules.{u} (structureSheafRing X')) d).map
          ((DCAG.DerivedPullback.Composition.modulePullbackComp g' f).hom.app M) ≫
        (DerivedCategory.singleFunctor
              (SheafOfModules.{u} (structureSheafRing X')) d).map
            ((eqToHom (congrArg (fun k : X' ⟶ S ↦ modulePullback k) w)).app M) ≫
          (DerivedCategory.singleFunctor
            (SheafOfModules.{u} (structureSheafRing X')) d).map
            ((DCAG.DerivedPullback.Composition.modulePullbackComp f' g).inv.app M) := by
    simp only [modulePullbackSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      eqToIso.hom, Functor.map_comp]
  have hsa : (DerivedCategory.singleFunctor
            (SheafOfModules.{u} (structureSheafRing X')) d).map
          ((DCAG.DerivedPullback.Composition.modulePullbackComp g' f).inv.app M) ≫
        (DerivedCategory.singleFunctor
            (SheafOfModules.{u} (structureSheafRing X')) d).map
          ((DCAG.DerivedPullback.Composition.modulePullbackComp g' f).hom.app M) = 𝟙 _ := by
    rw [← (DerivedCategory.singleFunctor
        (SheafOfModules.{u} (structureSheafRing X')) d).map_comp,
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  exact DCAG.AlgebraicGeometry.TopDegreeBaseChange.SingleComparison.squareChainIso
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (derivedToOrdinaryPullbackSingle_comp f' g d M)
    (derivedToOrdinaryPullbackSingle_comp g' f d M)
    (derivedToOrdinaryPullbackSingle_congrLeft g' f' f g w M d)
    hs ((derivedPullbackCompIsoCanonical f' g).inv_hom_id_app _) hsa

/-- The comparison of the two iterated derived pullbacks is natural. -/
theorem iteratedComparison_naturality (w : g' ≫ f = f' ≫ g)
    {Z Z' : DerivedCategory (SheafOfModules.{u} (structureSheafRing S))} (φ : Z ⟶ Z') :
    (derivedPullback g').map ((derivedPullback f).map φ) ≫
        (derivedPullbackCompIsoLeft f' g' g f w.symm).hom.app Z' ≫
          (derivedPullbackCompIsoCanonical f' g).inv.app Z' =
      ((derivedPullbackCompIsoLeft f' g' g f w.symm).hom.app Z ≫
          (derivedPullbackCompIsoCanonical f' g).inv.app Z) ≫
        (derivedPullback f').map ((derivedPullback g).map φ) :=
  compChain _ _ _ _ _ _ _
    ((derivedPullbackCompIsoLeft f' g' g f w.symm).hom.naturality φ)
    ((derivedPullbackCompIsoCanonical f' g).inv.naturality φ)

/-- The derived counit at a single complex, pulled back along `f'`. -/
theorem pullback_derivedCounit (M : SheafOfModules.{u} (structureSheafRing S')) :
    (derivedPullback f').map
          ((derivedPullback g).map (singlePushforwardComparison g M 0)) ≫
        (derivedPullback f').map
          ((derivedAdjunction g).counit.app
            ((DerivedCategory.singleFunctor
              (SheafOfModules.{u} (structureSheafRing S')) 0).obj M)) =
      (derivedPullback f').map
          (derivedToOrdinaryPullbackSingle g ((modulePushforward g).obj M) 0) ≫
        (derivedPullback f').map
          ((DerivedCategory.singleFunctor
            (SheafOfModules.{u} (structureSheafRing S')) 0).map
            ((modulePullbackPushforwardAdjunction g).counit.app M)) := by
  rw [← (derivedPullback f').map_comp, ← (derivedPullback f').map_comp]
  exact congrArg (derivedPullback f').map
    (derivedCounit_singlePushforwardComparison g 0 M)

/-- The derived counit at a single complex along `g'`, preceded by the derived pullback of a
morphism into a direct image. -/
theorem derivedCounit_single_naturality
    {B : SheafOfModules.{u} (structureSheafRing X)}
    (N : SheafOfModules.{u} (structureSheafRing X'))
    (ψ : B ⟶ (modulePushforward g').obj N) :
    (derivedPullback g').map
          ((DerivedCategory.singleFunctor
            (SheafOfModules.{u} (structureSheafRing X)) 0).map ψ) ≫
        (derivedPullback g').map (singlePushforwardComparison g' N 0) ≫
          (derivedAdjunction g').counit.app
            ((DerivedCategory.singleFunctor
              (SheafOfModules.{u} (structureSheafRing X')) 0).obj N) =
      derivedToOrdinaryPullbackSingle g' B 0 ≫
        (DerivedCategory.singleFunctor
              (SheafOfModules.{u} (structureSheafRing X')) 0).map
            ((modulePullback g').map ψ) ≫
          (DerivedCategory.singleFunctor
            (SheafOfModules.{u} (structureSheafRing X')) 0).map
            ((modulePullbackPushforwardAdjunction g').counit.app N) := by
  rw [derivedCounit_singlePushforwardComparison, ← Category.assoc,
    DCAG.AlgebraicGeometry.TopDegreeBaseChange.derivedToOrdinaryPullbackSingle_naturality
      g' ψ 0, Category.assoc]

/-- The derived base-change map of the transposed square at the structure sheaf in degree zero is
the ordinary comparison `psi`, for an isomorphism `nu : f'^*𝒪_{S'} ⟶ 𝒪_{X'}` compatible with it. -/
@[sga "4 XVII 4.2.13" "special case"]
theorem derivedBaseChangeMap_singleUnit_eq_of (w : g' ≫ f = f' ≫ g)
    (psi : (modulePullback f).obj
          ((modulePushforward g).obj (SheafOfModules.unit (structureSheafRing S'))) ⟶
        (modulePushforward g').obj (SheafOfModules.unit (structureSheafRing X')))
    (nu : (modulePullback f').obj (SheafOfModules.unit (structureSheafRing S')) ⟶
      SheafOfModules.unit (structureSheafRing X'))
    (h5 : (modulePullbackSquareIso g' f' f g w).hom.app
            ((modulePushforward g).obj (SheafOfModules.unit (structureSheafRing S'))) ≫
          (modulePullback f').map
              ((modulePullbackPushforwardAdjunction g).counit.app
                (SheafOfModules.unit (structureSheafRing S'))) ≫
            nu =
        (modulePullback g').map psi ≫
          (modulePullbackPushforwardAdjunction g').counit.app
            (SheafOfModules.unit (structureSheafRing X'))) :
    (derivedPullback f).map
          (singlePushforwardComparison g (SheafOfModules.unit (structureSheafRing S')) 0) ≫
        DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap f' g' g f w.symm
            ((singleFunctor _ 0).obj (SheafOfModules.unit (structureSheafRing S'))) ≫
          (derivedPushforward g').map
            (derivedToOrdinaryPullbackSingle f'
                (SheafOfModules.unit (structureSheafRing S')) 0 ≫
              (singleFunctor _ 0).map nu) =
      derivedToOrdinaryPullbackSingle f
          ((modulePushforward g).obj (SheafOfModules.unit (structureSheafRing S'))) 0 ≫
        (singleFunctor _ 0).map psi ≫
          singlePushforwardComparison g' (SheafOfModules.unit (structureSheafRing X')) 0 := by
  have h5' := ((DCAG.SingleComparison.map_comp_three
        (singleFunctor (SheafOfModules.{u} (structureSheafRing X')) 0) _ _ _).symm.trans
      (congrArg (singleFunctor (SheafOfModules.{u} (structureSheafRing X')) 0).map h5)).trans
    ((singleFunctor (SheafOfModules.{u} (structureSheafRing X')) 0).map_comp _ _)
  refine ((derivedAdjunction g').homEquiv _ _).symm.injective ?_
  exact (DCAG.SingleComparison.transpose_three (derivedAdjunction g') _ _ _
      (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap_adjoint f' g' g f w.symm
        ((singleFunctor _ 0).obj (SheafOfModules.unit (structureSheafRing S'))))).trans
    ((DCAG.SingleComparison.mainChain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (iteratedComparison_naturality g' f' f g w
          (singlePushforwardComparison g (SheafOfModules.unit (structureSheafRing S')) 0))
        (pullback_derivedCounit f' g (SheafOfModules.unit (structureSheafRing S')))
        (derivedToOrdinaryPullbackSingle_naturality f'
          ((modulePullbackPushforwardAdjunction g).counit.app
            (SheafOfModules.unit (structureSheafRing S'))) 0)
        (derivedToOrdinaryPullbackSingle_squareLeft g' f' f g w
          ((modulePushforward g).obj (SheafOfModules.unit (structureSheafRing S'))) 0)
        h5'
        (derivedCounit_single_naturality g'
          (SheafOfModules.unit (structureSheafRing X')) psi)).trans
      (DCAG.SingleComparison.transpose_two (derivedAdjunction g') _ _ _
        (Adjunction.homEquiv_counit (derivedAdjunction g') _ _
          (singlePushforwardComparison g'
            (SheafOfModules.unit (structureSheafRing X')) 0))).symm)

/-- The derived base-change map of the transposed square at the structure sheaf in degree zero is an
isomorphism if the five maps it is made of are. -/
theorem isIso_derivedBaseChangeMap_singleUnit_of (w : g' ≫ f = f' ≫ g)
    (psi : (modulePullback f).obj
          ((modulePushforward g).obj (SheafOfModules.unit (structureSheafRing S'))) ⟶
        (modulePushforward g').obj (SheafOfModules.unit (structureSheafRing X')))
    (nu : (modulePullback f').obj (SheafOfModules.unit (structureSheafRing S')) ⟶
      SheafOfModules.unit (structureSheafRing X'))
    (h5 : (modulePullbackSquareIso g' f' f g w).hom.app
            ((modulePushforward g).obj (SheafOfModules.unit (structureSheafRing S'))) ≫
          (modulePullback f').map
              ((modulePullbackPushforwardAdjunction g).counit.app
                (SheafOfModules.unit (structureSheafRing S'))) ≫
            nu =
        (modulePullback g').map psi ≫
          (modulePullbackPushforwardAdjunction g').counit.app
            (SheafOfModules.unit (structureSheafRing X')))
    (hPg : IsIso (singlePushforwardComparison g (SheafOfModules.unit (structureSheafRing S')) 0))
    (hPg' : IsIso
      (singlePushforwardComparison g' (SheafOfModules.unit (structureSheafRing X')) 0))
    (hDf : IsIso (derivedToOrdinaryPullbackSingle f
      ((modulePushforward g).obj (SheafOfModules.unit (structureSheafRing S'))) 0))
    (hDf' : IsIso
      (derivedToOrdinaryPullbackSingle f' (SheafOfModules.unit (structureSheafRing S')) 0))
    (hnu : IsIso nu) (hpsi : IsIso psi) :
    IsIso (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap f' g' g f w.symm
      ((singleFunctor _ 0).obj (SheafOfModules.unit (structureSheafRing S')))) := by
  refine (isIso_comp_left_iff ((derivedPullback f).map
      (singlePushforwardComparison g (SheafOfModules.unit (structureSheafRing S')) 0)) _).1
    ((isIso_comp_right_iff _ ((derivedPushforward g').map
      (derivedToOrdinaryPullbackSingle f' (SheafOfModules.unit (structureSheafRing S')) 0 ≫
        (singleFunctor _ 0).map nu))).1 ?_)
  rw [assoc, derivedBaseChangeMap_singleUnit_eq_of g' f' f g w psi nu h5]
  infer_instance

end DCAG.AlgebraicGeometry.TopDegreeBaseChange
