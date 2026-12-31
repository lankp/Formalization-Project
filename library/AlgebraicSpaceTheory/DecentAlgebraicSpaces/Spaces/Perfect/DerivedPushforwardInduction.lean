/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedPushforwardInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisRelative
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Induction along elementary distinguished squares for derived direct images

Let `x : X ⟶ Z` be a morphism of algebraic spaces, with `X` quasi-compact and quasi-separated, `P`
a triangulated subcategory of `D(𝒪_Z)`, and `𝓔_Y ⊆ D(𝒪_Y)` classes of objects that are stable
under étale restriction.  If `R(y ≫ x)_* E` lies in `P` for every affine `y : Y ⟶ X` étale over `X`
and every `E` in `𝓔_Y`, then `Rx_* E` lies in `P` for every `E` in `𝓔_X`.  This is the induction
principle (Stacks 08GP) with the relative Mayer–Vietoris triangle (Stacks 08JK).

## Main definitions

* `AlgebraicGeometry.Space.restrictPushDerivedUnit`: the comparison between `e^* ⋙ Rg` and `g_* ∘
  e^*`.

## Main results

* `AlgebraicGeometry.Space.isRightDerivedFunctor_restrictPushDerivedUnit`: for an étale morphism
  `e` and a right derived functor `Rg` of `g_*`, the functor `e^* ⋙ Rg` is a right derived functor
  of `g_* ∘ e^*`.
* `AlgebraicGeometry.Space.prop_derivedPushforward_of_square`: the passage along an elementary
  distinguished square.
* `AlgebraicGeometry.Space.prop_derivedPushforward_of_affine`: the induction.

## References

* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 08JK](https://stacks.math.columbia.edu/tag/08JK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  CategoryTheory.Pretriangulated

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section RestrictPush

variable {U W Z : AlgebraicSpaces B S hS} (e : U ⟶ W) (he : IsEtale B S hS e.hom) (g : U ⟶ Z)
  (Rg : DerivedCategory (Modules.{u, u} B S hS U.1 U.2) ⥤
    DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))
  (αg : (modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rg)

/-- The comparison that makes `e^* ⋙ Rg` a right derived functor of `g_* ∘ e^*`. -/
def restrictPushDerivedUnit :
    (etaleModulePullback.{u, u} B S hS e he ⋙ modulePushforward B S hS g).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ ((etaleModulePullback.{u, u} B S hS e he).mapDerivedCategory ⋙ Rg) :=
  Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl
      (etaleModulePullback.{u, u} B S hS e he ⋙ modulePushforward B S hS g))
      (ComplexShape.up ℤ)).inv DerivedCategory.Qh ≫
    Functor.whiskerLeft ((etaleModulePullback.{u, u} B S hS e he).mapHomotopyCategory
      (ComplexShape.up ℤ)) αg ≫
    Functor.whiskerRight (etaleModulePullback.{u, u} B S hS e he).mapDerivedCategoryFactorsh.inv
      Rg

/-- For an étale morphism `e` and a right derived functor `Rg` of `g_*`, the functor `e^* ⋙ Rg` is
a right derived functor of `g_* ∘ e^*`. -/
theorem isRightDerivedFunctor_restrictPushDerivedUnit
    [Rg.IsRightDerivedFunctor αg
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS U.1 U.2) (ComplexShape.up ℤ))] :
    ((etaleModulePullback.{u, u} B S hS e he).mapDerivedCategory ⋙ Rg).IsRightDerivedFunctor
      (restrictPushDerivedUnit B S hS e he g Rg αg)
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)) := by
  have := isGrothendieckAbelian_modules B S hS W.1 W.2
  refine DCAG.Cohomology.Localization.rightDerived_of_kInjectives _ _ _ fun I hI ↦ ?_
  have hI' := isKInjective_etaleModulePullback B S hS e he
    (etaleModuleLowerShriekAdjunction B S hS e he) I hI
  have h2 : IsIso (αg.app (((etaleModulePullback.{u, u} B S hS e he).mapHomotopyCategory
      (ComplexShape.up ℤ)).obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))) :=
    isIso_app_of_isKInjective_modulePushforward B S hS g DerivedCategory.Qh Rg αg
      (((etaleModulePullback.{u, u} B S hS e he).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) hI'
  simp only [restrictPushDerivedUnit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  infer_instance

end RestrictPush

section Square

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with `P = U ×_W V`, and `w : W ⟶ Z`
a morphism.  If a triangulated subcategory of `D(𝒪_Z)` contains the derived direct images of
`E|_U`, `E|_V` and `E|_P`, then it contains `Rw_* E`, by the relative Mayer–Vietoris triangle
(Stacks 08JK). -/
theorem prop_derivedPushforward_of_square {W : AlgebraicSpaces B S hS}
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) {Z : AlgebraicSpaces B S hS}
    (w : W ⟶ Z) (P : ObjectProperty (DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (Rw : DerivedCategory (Modules.{u, u} B S hS W.1 W.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))
    (αw : (modulePushforward B S hS w).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rw)
    [Rw.IsRightDerivedFunctor αw
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))]
    (Ra : DerivedCategory (Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))
    (αa : (modulePushforward B S hS (edsOpenHom B S hS hsq ≫ w)).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Ra)
    [Ra.IsRightDerivedFunctor αa (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (Rb : DerivedCategory
        (Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))
    (αb : (modulePushforward B S hS (edsEtaleHom B S hS hsq ≫ w)).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rb)
    [Rb.IsRightDerivedFunctor αb (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (Rc : DerivedCategory
        (Modules.{u, u} B S hS (edsInter B S hS hsq).1 (edsInter B S hS hsq).2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))
    (αc : (modulePushforward B S hS (edsInterHom B S hS hsq ≫ w)).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rc)
    [Rc.IsRightDerivedFunctor αc (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    (hA : P (Ra.obj ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj E)))
    (hB : P (Rb.obj ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj E)))
    (hC : P (Rc.obj ((etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
      (isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E))) :
    P (Rw.obj E) := by
  have hU := isRightDerivedFunctor_restrictPushDerivedUnit B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq) (edsOpenHom B S hS hsq ≫ w) Ra αa
  have hV := isRightDerivedFunctor_restrictPushDerivedUnit B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq) (edsEtaleHom B S hS hsq ≫ w) Rb αb
  have hP := isRightDerivedFunctor_restrictPushDerivedUnit B S hS (edsInterHom B S hS hsq)
    (isEtale_edsInterHom B S hS hsq) (edsInterHom B S hS hsq ≫ w) Rc αc
  obtain ⟨fU, fV', gU, gV, δ, hT⟩ :=
    exists_mem_distTriang_edsRelativeMayerVietoris B S hS hsq w Rw _ _ _ αw
      (restrictPushDerivedUnit B S hS (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq)
        (edsOpenHom B S hS hsq ≫ w) Ra αa)
      (restrictPushDerivedUnit B S hS (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)
        (edsEtaleHom B S hS hsq ≫ w) Rb αb)
      (restrictPushDerivedUnit B S hS (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq)
        (edsInterHom B S hS hsq ≫ w) Rc αc)
      inferInstance hU hV hP E
  have hmid := P.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished _ _) hA hB
  exact P.ext_of_isTriangulatedClosed₁ _ hT hmid hC

end Square

section Induction

/-- Every direct image functor on modules has a right derived functor. -/
private theorem exists_isRightDerivedFunctor_modulePushforward {Y Z : AlgebraicSpaces B S hS}
    (m : Y ⟶ Z) :
    ∃ (R : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) ⥤
        DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))
      (α : (modulePushforward B S hS m).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R),
      R.IsRightDerivedFunctor α (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) := by
  have := hasRightDerivedFunctor_mapMayerVietorisFunctor_modules B S hS (X := Y) (Z := Z)
    (modulePushforward B S hS m)
  exact ⟨_, ((modulePushforward B S hS m).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)), inferInstance⟩

/-- The property of a morphism `m : Y ⟶ Z` that `Rm_*` maps `𝓔` to `P`. -/
private def DerivedPushforwardMapsTo {Y Z : AlgebraicSpaces B S hS} (m : Y ⟶ Z)
    (𝓔 : ObjectProperty (DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)))
    (P : ObjectProperty (DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))) : Prop :=
  ∀ E, 𝓔 E → ∀ (R : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))
    (α : (modulePushforward B S hS m).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ R),
    R.IsRightDerivedFunctor α (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) → P (R.obj E)

/-- The property `DerivedPushforwardMapsTo` passes along elementary distinguished squares. -/
private theorem derivedPushforwardMapsTo_of_square {W Z : AlgebraicSpaces B S hS}
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) (w : W ⟶ Z)
    (P : ObjectProperty (DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (𝓔 : ∀ Y : AlgebraicSpaces B S hS,
      ObjectProperty (DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)))
    (h𝓔 : ∀ {Y Y' : AlgebraicSpaces B S hS} (e : Y' ⟶ Y) (he : IsEtale B S hS e.hom) E,
      𝓔 Y E → 𝓔 Y' ((etaleModulePullback.{u, u} B S hS e he).mapDerivedCategory.obj E))
    (hU : DerivedPushforwardMapsTo B S hS (edsOpenHom B S hS hsq ≫ w) (𝓔 _) P)
    (hV : DerivedPushforwardMapsTo B S hS (edsEtaleHom B S hS hsq ≫ w) (𝓔 _) P)
    (hI : DerivedPushforwardMapsTo B S hS (edsInterHom B S hS hsq ≫ w) (𝓔 _) P) :
    DerivedPushforwardMapsTo B S hS w (𝓔 _) P := fun E hE R α _ ↦ by
  obtain ⟨Ra, αa, _⟩ := exists_isRightDerivedFunctor_modulePushforward B S hS
    (edsOpenHom B S hS hsq ≫ w)
  obtain ⟨Rb, αb, _⟩ := exists_isRightDerivedFunctor_modulePushforward B S hS
    (edsEtaleHom B S hS hsq ≫ w)
  obtain ⟨Rc, αc, _⟩ := exists_isRightDerivedFunctor_modulePushforward B S hS
    (edsInterHom B S hS hsq ≫ w)
  exact prop_derivedPushforward_of_square B S hS hsq w P R α Ra αa Rb αb Rc αc E
    (hU _ (h𝓔 _ _ E hE) Ra αa inferInstance) (hV _ (h𝓔 _ _ E hE) Rb αb inferInstance)
    (hI _ (h𝓔 _ _ E hE) Rc αc inferInstance)

/-- Let `x : X ⟶ Z` be a morphism of algebraic spaces, with `X` quasi-compact and quasi-separated,
`P` a triangulated subcategory of `D(𝒪_Z)` and `𝓔_Y ⊆ D(𝒪_Y)` classes of objects that are stable
under étale restriction.  If `R(y ≫ x)_*` maps `𝓔_Y` to `P` for every affine `y : Y ⟶ X` étale over
`X`, then `Rx_*` maps `𝓔_X` to `P`. -/
theorem prop_derivedPushforward_of_affine
    {X Z : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1) (x : X ⟶ Z)
    (P : ObjectProperty (DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (𝓔 : ∀ Y : AlgebraicSpaces B S hS,
      ObjectProperty (DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)))
    (h𝓔 : ∀ {Y Y' : AlgebraicSpaces B S hS} (e : Y' ⟶ Y) (he : IsEtale B S hS e.hom) E,
      𝓔 Y E → 𝓔 Y' ((etaleModulePullback.{u, u} B S hS e he).mapDerivedCategory.obj E))
    (haff : ∀ (Y : AlgebraicSpaces B S hS) (y : Y ⟶ X), IsEtale B S hS y.hom →
      IsAffineSpace B S hS Y.1 → ∀ E, 𝓔 Y E →
      ∀ (R : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) ⥤
          DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))
        (α : (modulePushforward B S hS (y ≫ x)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R),
        R.IsRightDerivedFunctor α
          (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ)) →
        P (R.obj E))
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : 𝓔 X E)
    (R : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))
    (α : (modulePushforward B S hS x).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))] :
    P (R.obj E) := by
  have hcongr {Y : AlgebraicSpaces B S hS} {m m' : Y ⟶ Z} (h : m = m')
      (hm : DerivedPushforwardMapsTo B S hS m (𝓔 Y) P) :
      DerivedPushforwardMapsTo B S hS m' (𝓔 Y) P :=
    h ▸ hm
  have key := qcqs_induction_on_self B S hS X hXqc hXqs
    (fun Yp φ ↦ ∀ hY : IsAlgebraicSpace B S hS Yp, IsEtale B S hS φ →
      DerivedPushforwardMapsTo B S hS (Y := ⟨Yp, hY⟩) (ObjectProperty.homMk φ ≫ x) (𝓔 _) P)
    (fun V hV hY hφ ↦ haff ⟨V.1.left.1, hY⟩ (ObjectProperty.homMk V.1.hom.hom) hφ hV) ?_
  · exact hcongr (ObjectProperty.hom_ext _ (Category.id_comp _))
      (key X.2 (isEtale_id B S hS X.1)) E hE R α inferInstance
  intro W V U f hcomm hsq _ _ _ _ hU hV hI hY _
  let W' : AlgebraicSpaces B S hS := ⟨W.1.left.1, hY⟩
  have hsq' : IsElementaryDistinguishedSquare B S hS W'.2 U f := hsq
  refine derivedPushforwardMapsTo_of_square B S hS hsq'
    (ObjectProperty.homMk W.1.hom.hom ≫ x) P 𝓔 h𝓔
    (hcongr ?_
      (hU hsq'.isOpenSubspace.1 (isEtale_comp B S hS (isEtale_edsOpenHom B S hS hsq') W.2)))
    (hcongr ?_ (hV hsq'.isAlgebraicSpace V.2)) (hcongr ?_ (hI (edsInter B S hS hsq').2 ?_))
  · exact (congrArg (· ≫ x) (ObjectProperty.hom_ext _ rfl)).trans (Category.assoc _ _ _)
  · exact (congrArg (· ≫ x) (ObjectProperty.hom_ext _ hcomm.symm)).trans (Category.assoc _ _ _)
  · exact (congrArg (· ≫ x) (ObjectProperty.hom_ext _ (Category.assoc _ _ _).symm)).trans
      (Category.assoc _ _ _)
  · simpa only [Category.assoc] using isEtale_comp B S hS (f := pullback.fst U.ι f ≫ U.ι)
      (isEtale_edsInterHom B S hS hsq') W.2

end Induction

end AlgebraicGeometry.Space

end
