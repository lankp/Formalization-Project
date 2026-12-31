/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/ExtensionByZeroBaseChangeComparison.lean,
ExtensionByZeroHomotopyBaseChange.lean,
ExtensionByZeroDerivedBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ExtensionByZero.KFlatResolution
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ExtensionByZero.ModuleBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Preliminaries.Categories.Adjunction.MateComparison
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryOfNatIsoRightUnit
public import Preliminaries.DerivedCategories.HomotopyCategory.MapHomotopyCategoryMate
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition

/-!
# Extension by zero commutes with derived base change

Consider a cartesian square of algebraic spaces with `u` étale:

```
T' --u'--> T
|t'        |t
v          v
U ---u---> W
```

## Main results

* `isIso_extensionByZeroBaseChange_canonical_app_of_isPullback`: the base change map
  `u'_!(Lt'^* A) ⟶ Lt^*(u_! A)` is an isomorphism for each object `A` of `D(𝒪_U)`.

## Implementation notes

The base change map of a complex `M` is compared with the map `u'_!(t'^* M) ⟶ t^*(u_! M)` in the
homotopy category.  The local instances fix the structures of abelian and preadditive category on
modules for which the derived pullback is stated.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03D6, 03DJ, 03G8, 03LW
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom
open DCAG.Cohomology.DerivedBaseChangeOfToposHom

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 2000] SheafOfModules.instAbelian
attribute [local instance 3000] Abelian.toPreadditive

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The pullback of complexes of modules along a morphism of algebraic spaces, on homotopy
categories. -/
abbrev smallEtaleModulePullbackMapHomotopy {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
        (ComplexShape.up ℤ) ⥤
      HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
        (ComplexShape.up ℤ) :=
  DCAG.Cohomology.DerivedPushforward.pullbackMapHomotopy (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

/-- The comparison map `Lf^* ⟶ f^*` on homotopy categories. -/
abbrev smallEtaleDerivedModulePullbackComparison' {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    DerivedCategory.Qh ⋙ smallEtaleDerivedModulePullback B S hS f ⟶
      smallEtaleModulePullbackMapHomotopy f ⋙
        DerivedCategory.Qh (C := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  derivedPullbackComparison' (X := smallEtaleRingedTopos B S hS X)
    (Z := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

/-- The isomorphism `g^* ⋙ f^* ≅ k^*` on homotopy categories, for `f ≫ g = k`. -/
def smallEtalePullbackMapHomotopyFactorIso {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k) :
    smallEtaleModulePullbackMapHomotopy g ⋙ smallEtaleModulePullbackMapHomotopy f ≅
      smallEtaleModulePullbackMapHomotopy k :=
  haveI := RingedToposHom.pullbackModules_additive
    (RingedToposHom.comp.{u, u + 1, u, u, u + 1, u, u, u + 1, u}
      (smallEtaleRingedToposHom B S hS g) (smallEtaleRingedToposHom B S hS f))
  pullbackMapHomotopyCompIso (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (Z := smallEtaleRingedTopos B S hS Z)
      (smallEtaleRingedToposHom B S hS f) (smallEtaleRingedToposHom B S hS g) ≪≫
    DCAG.Homology.mapHomotopyCategoryIso
      (smallEtaleRingedToposHomCompTwoIso B S hS f g).pullbackModulesIso (ComplexShape.up ℤ) ≪≫
    eqToIso (congrArg (fun m : X ⟶ Z ↦ smallEtaleModulePullbackMapHomotopy m) h)

/-- The isomorphisms `Lg^* ⋙ Lf^* ≅ Lk^*` and `g^* ⋙ f^* ≅ k^*` are compatible with the comparison
maps `Lf^* ⟶ f^*`. -/
theorem smallEtaleDerivedPullbackFactorIso_hom_app_comp {X Y Z : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k)
    (M : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))
      (ComplexShape.up ℤ)) :
    (smallEtaleDerivedPullbackFactorIso B S hS f g k h).hom.app (DerivedCategory.Qh.obj M) ≫
        (smallEtaleDerivedModulePullbackComparison' k).app M =
      (smallEtaleDerivedModulePullback B S hS f).map
          ((smallEtaleDerivedModulePullbackComparison' g).app M) ≫
        (smallEtaleDerivedModulePullbackComparison' f).app
          ((smallEtaleModulePullbackMapHomotopy g).obj M) ≫
        DerivedCategory.Qh.map ((smallEtalePullbackMapHomotopyFactorIso f g k h).hom.app M) := by
  subst h
  have h₁ := derivedPullbackCompComparison_app_comp_derivedPullbackComparison_app'
    (smallEtaleRingedToposHom B S hS f) (smallEtaleRingedToposHom B S hS g) M
  have h₂ := derivedPullbackIsoOfTwoIso_hom_fac (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHomCompTwoIso B S hS f g) M
  have e : (smallEtaleDerivedPullbackFactorIso B S hS f g (f ≫ g) rfl).hom.app
      (DerivedCategory.Qh.obj M) =
      (smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS f g).hom.app (DerivedCategory.Qh.obj M) := by
    simp [smallEtaleDerivedPullbackFactorIso]
  rw [e, smallEtaleDerivedPullbackCompIsoOfTwoIso_hom_app, Category.assoc]
  dsimp only [smallEtaleDerivedModulePullbackComparison', smallEtaleModulePullbackMapHomotopy]
  rw [h₂, reassoc_of% h₁]
  simp only [smallEtalePullbackMapHomotopyFactorIso, pullbackMapHomotopyCompIso, Iso.trans_hom,
    NatTrans.comp_app, eqToIso_refl, Iso.refl_hom, Category.comp_id,
    CategoryTheory.Functor.map_comp, DCAG.Homology.mapHomotopyCategoryIso]

/-- The components of `DerivedPullbackComposition.squareIso`. -/
theorem DerivedPullbackComposition.squareIso_hom_app (P : DerivedPullbackComposition B S hS)
    {T T' U Z : AlgebraicSpaces B S hS} (u' : T' ⟶ T) (t : T ⟶ Z) (t' : T' ⟶ U) (u : U ⟶ Z)
    (h : u' ≫ t = t' ≫ u)
    (M : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))) :
    (P.squareIso u' t t' u h).hom.app M =
      (P.iso t' u (u' ≫ t) h.symm).hom.app M ≫ (P.iso u' t (u' ≫ t) rfl).inv.app M :=
  rfl

/-- The isomorphisms of `DerivedPullbackComposition.canonical` and `g^* ⋙ f^* ≅ k^*` are compatible
with the comparison maps `Lf^* ⟶ f^*`. -/
theorem canonical_iso_hom_app_comp {X Y Z : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k)
    (M : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))
      (ComplexShape.up ℤ)) :
    ((DerivedPullbackComposition.canonical B S hS).iso f g k h).hom.app
          (DerivedCategory.Qh.obj M) ≫
        (smallEtaleDerivedModulePullbackComparison' k).app M =
      (smallEtaleDerivedModulePullback B S hS f).map
          ((smallEtaleDerivedModulePullbackComparison' g).app M) ≫
        (smallEtaleDerivedModulePullbackComparison' f).app
          ((smallEtaleModulePullbackMapHomotopy g).obj M) ≫
        DerivedCategory.Qh.map ((smallEtalePullbackMapHomotopyFactorIso f g k h).hom.app M) :=
  smallEtaleDerivedPullbackFactorIso_hom_app_comp f g k h M

/-- For a commutative square, the isomorphisms `Lu^* ⋙ Lt'^* ≅ Lt^* ⋙ Lu'^*` and `u^* ⋙ t'^* ≅ t^* ⋙
u'^*` are compatible with the comparison maps `Lf^* ⟶ f^*`. -/
theorem squareIso_canonical_hom_app_comp {T T' U Z : AlgebraicSpaces B S hS} (u' : T' ⟶ T)
    (t : T ⟶ Z) (t' : T' ⟶ U) (u : U ⟶ Z) (h : u' ≫ t = t' ≫ u)
    (N : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))
      (ComplexShape.up ℤ)) :
    ((DerivedPullbackComposition.canonical B S hS).squareIso u' t t' u h).hom.app
          (DerivedCategory.Qh.obj N) ≫
        (smallEtaleDerivedModulePullback B S hS u').map
          ((smallEtaleDerivedModulePullbackComparison' t).app N) ≫
        (smallEtaleDerivedModulePullbackComparison' u').app
          ((smallEtaleModulePullbackMapHomotopy t).obj N) =
      (smallEtaleDerivedModulePullback B S hS t').map
          ((smallEtaleDerivedModulePullbackComparison' u).app N) ≫
        (smallEtaleDerivedModulePullbackComparison' t').app
          ((smallEtaleModulePullbackMapHomotopy u).obj N) ≫
        DerivedCategory.Qh.map
          (((smallEtalePullbackMapHomotopyFactorIso t' u (u' ≫ t) h.symm).hom ≫
            (smallEtalePullbackMapHomotopyFactorIso u' t (u' ≫ t) rfl).inv).app N) := by
  rw [DerivedPullbackComposition.squareIso_hom_app]
  exact Iso.hom_inv_app_comp_eq_of_comparisons _ _ _ _ _ _
    (smallEtaleDerivedModulePullbackComparison' (u' ≫ t)) _ _ N
    (canonical_iso_hom_app_comp t' u (u' ≫ t) h.symm N)
    (canonical_iso_hom_app_comp u' t (u' ≫ t) rfl N)

/-- On homotopy categories, extension by zero along an étale morphism is left adjoint to pullback.
-/
def etaleLowerShriekHomotopyAdjunction {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) :
    (etaleExtensionByZero B S hS f hf).mapHomotopyCategory (ComplexShape.up ℤ) ⊣
      smallEtaleModulePullbackMapHomotopy f :=
  (Adjunction.mapHomotopyCategoryAdjunction (G := etaleExtensionByZero B S hS f hf)
      (F := etaleRestriction B S hS f hf) (etaleModuleLowerShriekAdjunction B S hS f hf)
      (ComplexShape.up ℤ)).ofNatIsoRight
    (DCAG.Cohomology.DerivedPullbackAlongIso.mapHomotopyCategoryIso
      (pullbackModulesIsoEtaleRestriction B S hS f hf) (ComplexShape.up ℤ)).symm

/-- For `f` étale, the isomorphism of `Lf^*` with the functor induced by the restriction of modules
is compatible with the comparison map `Lf^* ⟶ f^*`. -/
theorem smallEtaleDerivedModulePullbackIsoOfIsEtale_hom_app_comp' {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (N : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
      (ComplexShape.up ℤ)) :
    (smallEtaleDerivedModulePullbackIsoOfIsEtale B S hS f hf).hom.app (DerivedCategory.Qh.obj N) ≫
        (etaleRestriction B S hS f hf).mapDerivedCategoryFactorsh.hom.app N =
      (smallEtaleDerivedModulePullbackComparison' f).app N ≫
        DerivedCategory.Qh.map ((DCAG.Cohomology.DerivedPullbackAlongIso.mapHomotopyCategoryIso
          (pullbackModulesIsoEtaleRestriction B S hS f hf)
            (ComplexShape.up ℤ)).symm.inv.app N) := by
  let := Functor.isLeftDerivedFunctor_of_inverts (smallEtaleModuleQuasiIso B S hS Y)
    (etaleRestriction B S hS f hf).mapDerivedCategory
    (etaleRestriction B S hS f hf).mapDerivedCategoryFactorsh
  exact Functor.leftDerivedNatTrans_app (smallEtaleDerivedModulePullback B S hS f)
    (etaleRestriction B S hS f hf).mapDerivedCategory
    (smallEtaleDerivedModulePullbackComparison B S hS f)
    (etaleRestriction B S hS f hf).mapDerivedCategoryFactorsh.hom
    (smallEtaleModuleQuasiIso B S hS Y)
    (Functor.isoWhiskerRight
      (DCAG.Cohomology.DerivedPullbackAlongIso.mapHomotopyCategoryIso
        (pullbackModulesIsoEtaleRestriction B S hS f hf) (ComplexShape.up ℤ))
      DerivedCategory.Qh).hom N

/-- For `f` étale, the units of the adjunctions `f_! ⊣ Lf^*` and `f_! ⊣ f^*` are compatible with the
comparison maps. -/
theorem etaleDerivedLowerShriekAdjunction_unit_app_comp {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (M : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
      (ComplexShape.up ℤ)) :
    (etaleDerivedLowerShriekAdjunction B S hS f hf).unit.app (DerivedCategory.Qh.obj M) ≫
        (smallEtaleDerivedModulePullback B S hS f).map
          ((etaleExtensionByZero B S hS f hf).mapDerivedCategoryFactorsh.hom.app M) ≫
        (smallEtaleDerivedModulePullbackComparison' f).app
          (((etaleExtensionByZero B S hS f hf).mapHomotopyCategory (ComplexShape.up ℤ)).obj M) =
      DerivedCategory.Qh.map ((etaleLowerShriekHomotopyAdjunction f hf).unit.app M) :=
  mapDerivedCategoryAdjunction_ofNatIsoRight_unit_app_Qh (F := etaleExtensionByZero B S hS f hf)
    (G := etaleRestriction B S hS f hf) (hG := smallEtaleModulePullbackMapHomotopy f)
    (etaleModuleLowerShriekAdjunction B S hS f hf)
    (smallEtaleDerivedModulePullbackIsoOfIsEtale B S hS f hf)
    (DCAG.Cohomology.DerivedPullbackAlongIso.mapHomotopyCategoryIso
      (pullbackModulesIsoEtaleRestriction B S hS f hf) (ComplexShape.up ℤ)).symm
    (smallEtaleDerivedModulePullbackComparison' f)
    (smallEtaleDerivedModulePullbackIsoOfIsEtale_hom_app_comp' f hf)
    (etaleDerivedLowerShriekAdjunction B S hS f hf) rfl
    (etaleLowerShriekHomotopyAdjunction f hf) rfl M

/-- For `f` étale, the comparison map `Lf^* M ⟶ f^* M` is an isomorphism for each complex `M`. -/
theorem isIso_smallEtaleDerivedModulePullbackComparison'_app {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (N : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
      (ComplexShape.up ℤ)) :
    IsIso ((smallEtaleDerivedModulePullbackComparison' f).app N) :=
  IsIso.of_isIso_fac_right
    (smallEtaleDerivedModulePullbackIsoOfIsEtale_hom_app_comp' f hf N).symm

/-- For `f` étale, the comparison map `Lf^* ⟶ f^*` is an isomorphism. -/
theorem isIso_smallEtaleDerivedModulePullbackComparison' {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    IsIso (smallEtaleDerivedModulePullbackComparison' f) :=
  have := isIso_smallEtaleDerivedModulePullbackComparison'_app f hf
  NatIso.isIso_of_isIso_app _

/-- The base change map `u'_!(t'^* M) ⟶ t^*(u_! M)` on homotopy categories: the inverse mate of the
isomorphism `u^* ⋙ t'^* ≅ t^* ⋙ u'^*`. -/
def extensionByZeroBaseChangeHomotopy {T T' U Z : AlgebraicSpaces B S hS} (u' : T' ⟶ T)
    (t : T ⟶ Z) (t' : T' ⟶ U) (u : U ⟶ Z) (hu : IsEtale B S hS u.hom)
    (hu' : IsEtale B S hS u'.hom) (h : u' ≫ t = t' ≫ u) :
    smallEtaleModulePullbackMapHomotopy t' ⋙
        (etaleExtensionByZero B S hS u' hu').mapHomotopyCategory (ComplexShape.up ℤ) ⟶
      (etaleExtensionByZero B S hS u hu).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        smallEtaleModulePullbackMapHomotopy t :=
  ((mateEquiv (etaleLowerShriekHomotopyAdjunction u hu)
    (etaleLowerShriekHomotopyAdjunction u' hu')).symm
      (TwoSquare.mk _ _ _ _ ((smallEtalePullbackMapHomotopyFactorIso t' u (u' ≫ t) h.symm).hom ≫
        (smallEtalePullbackMapHomotopyFactorIso u' t (u' ≫ t) rfl).inv)))

/-- The base change maps `u'_!(Lt'^* M) ⟶ Lt^*(u_! M)` and `u'_!(t'^* M) ⟶ t^*(u_! M)` of a complex
`M` are compatible with the comparison maps. -/
theorem extensionByZeroBaseChange_canonical_app_comp {T T' U Z : AlgebraicSpaces B S hS}
    (u' : T' ⟶ T) (t : T ⟶ Z) (t' : T' ⟶ U) (u : U ⟶ Z) (hu : IsEtale B S hS u.hom)
    (hu' : IsEtale B S hS u'.hom) (h : u' ≫ t = t' ≫ u)
    (M : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS U))
      (ComplexShape.up ℤ)) :
    ((DerivedPullbackComposition.canonical B S hS).extensionByZeroBaseChange u' t t' u hu hu'
          h).app (DerivedCategory.Qh.obj M) ≫
        (smallEtaleDerivedModulePullback B S hS t).map
          ((etaleExtensionByZero B S hS u hu).mapDerivedCategoryFactorsh.hom.app M) ≫
        (smallEtaleDerivedModulePullbackComparison' t).app
          (((etaleExtensionByZero B S hS u hu).mapHomotopyCategory (ComplexShape.up ℤ)).obj M) =
      (etaleExtensionByZero B S hS u' hu').mapDerivedCategory.map
          ((smallEtaleDerivedModulePullbackComparison' t').app M) ≫
        (etaleExtensionByZero B S hS u' hu').mapDerivedCategoryFactorsh.hom.app
          ((smallEtaleModulePullbackMapHomotopy t').obj M) ≫
        DerivedCategory.Qh.map ((extensionByZeroBaseChangeHomotopy u' t t' u hu hu' h).app M) := by
  have := isIso_smallEtaleDerivedModulePullbackComparison' u' hu'
  exact Adjunction.mateEquiv_symm_app_comp_of_eq (etaleDerivedLowerShriekAdjunction B S hS u hu)
    (etaleDerivedLowerShriekAdjunction B S hS u' hu')
    (etaleLowerShriekHomotopyAdjunction u hu) (etaleLowerShriekHomotopyAdjunction u' hu')
    (smallEtaleDerivedModulePullbackComparison' t') (smallEtaleDerivedModulePullbackComparison' t)
    (smallEtaleDerivedModulePullbackComparison' u) (smallEtaleDerivedModulePullbackComparison' u')
    (etaleExtensionByZero B S hS u hu).mapDerivedCategoryFactorsh
    (etaleExtensionByZero B S hS u' hu').mapDerivedCategoryFactorsh
    ((DerivedPullbackComposition.canonical B S hS).squareIso u' t t' u h).hom
    ((smallEtalePullbackMapHomotopyFactorIso t' u (u' ≫ t) h.symm).hom ≫
      (smallEtalePullbackMapHomotopyFactorIso u' t (u' ≫ t) rfl).inv)
    ((DerivedPullbackComposition.canonical B S hS).extensionByZeroBaseChange u' t t' u hu hu' h)
    rfl (extensionByZeroBaseChangeHomotopy u' t t' u hu hu' h) rfl
    (etaleDerivedLowerShriekAdjunction_unit_app_comp u hu)
    (etaleDerivedLowerShriekAdjunction_unit_app_comp u' hu')
    (squareIso_canonical_hom_app_comp u' t t' u h) M

/-- Let `M` be a complex. If the comparison maps `Lt'^* M ⟶ t'^* M` and `Lt^*(u_! M) ⟶ t^*(u_! M)`
and the base change map `u'_!(t'^* M) ⟶ t^*(u_! M)` are isomorphisms, then the base change map
`u'_!(Lt'^* M) ⟶ Lt^*(u_! M)` is an isomorphism. -/
theorem isIso_extensionByZeroBaseChange_canonical_app {T T' U Z : AlgebraicSpaces B S hS}
    (u' : T' ⟶ T) (t : T ⟶ Z) (t' : T' ⟶ U) (u : U ⟶ Z) (hu : IsEtale B S hS u.hom)
    (hu' : IsEtale B S hS u'.hom) (h : u' ≫ t = t' ≫ u)
    (M : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS U))
      (ComplexShape.up ℤ))
    [IsIso ((smallEtaleDerivedModulePullbackComparison' t').app M)]
    [IsIso ((smallEtaleDerivedModulePullbackComparison' t).app
      (((etaleExtensionByZero B S hS u hu).mapHomotopyCategory (ComplexShape.up ℤ)).obj M))]
    [IsIso ((extensionByZeroBaseChangeHomotopy u' t t' u hu hu' h).app M)] :
    IsIso (((DerivedPullbackComposition.canonical B S hS).extensionByZeroBaseChange u' t t' u hu
      hu' h).app (DerivedCategory.Qh.obj M)) :=
  IsIso.of_isIso_fac_right (extensionByZeroBaseChange_canonical_app_comp u' t t' u hu hu' h M)

/-- The pullback of modules along the composite of the morphisms of small étale ringed topoi of `f`
and `g` is additive. -/
instance additive_pullbackModules_comp {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((RingedToposHom.comp.{u, u + 1, u, u, u + 1, u, u, u + 1, u}
      (smallEtaleRingedToposHom B S hS g)
        (smallEtaleRingedToposHom B S hS f)).toModulesHom.pullbackModules).Additive :=
  RingedToposHom.pullbackModules_additive
    (RingedToposHom.comp.{u, u + 1, u, u, u + 1, u, u, u + 1, u}
      (smallEtaleRingedToposHom B S hS g) (smallEtaleRingedToposHom B S hS f))

/-- The adjunction `etaleLowerShriekHomotopyAdjunction`, with the right adjoint written as a functor
between homotopy categories. -/
def etaleLowerShriekMapHomotopyCategoryAdjunction {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) :
    (etaleExtensionByZero B S hS f hf).mapHomotopyCategory (ComplexShape.up ℤ) ⊣
      ((smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules).mapHomotopyCategory
        (ComplexShape.up ℤ) :=
  (Adjunction.mapHomotopyCategoryAdjunction (G := etaleExtensionByZero B S hS f hf)
      (F := etaleRestriction B S hS f hf) (etaleModuleLowerShriekAdjunction B S hS f hf)
      (ComplexShape.up ℤ)).ofNatIsoRight
    (DCAG.Cohomology.DerivedPullbackAlongIso.mapHomotopyCategoryIso
      (pullbackModulesIsoEtaleRestriction B S hS f hf) (ComplexShape.up ℤ)).symm

/-- The isomorphism `smallEtalePullbackMapHomotopyFactorIso`, with the pullbacks written as functors
between homotopy categories. -/
def smallEtalePullbackMapHomotopyCategoryFactorIso {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k) :
    ((smallEtaleRingedToposHom B S hS g).toModulesHom.pullbackModules).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙
        ((smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules).mapHomotopyCategory
          (ComplexShape.up ℤ) ≅
      ((smallEtaleRingedToposHom B S hS k).toModulesHom.pullbackModules).mapHomotopyCategory
        (ComplexShape.up ℤ) :=
  Functor.mapHomotopyCategoryCompIso
      (RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS f)
        (smallEtaleRingedToposHom B S hS g)).symm (ComplexShape.up ℤ) ≪≫
    DCAG.Homology.mapHomotopyCategoryIso
      (smallEtaleRingedToposHomCompTwoIso B S hS f g).pullbackModulesIso (ComplexShape.up ℤ) ≪≫
    eqToIso (congrArg (fun m : X ⟶ Z ↦
      ((smallEtaleRingedToposHom B S hS m).toModulesHom.pullbackModules).mapHomotopyCategory
        (ComplexShape.up ℤ)) h)

/-- The base change map on homotopy categories in terms of
`etaleLowerShriekMapHomotopyCategoryAdjunction` and
`smallEtalePullbackMapHomotopyCategoryFactorIso`. -/
theorem extensionByZeroBaseChangeHomotopy_eq {T T' U W : AlgebraicSpaces B S hS}
    (u' : T' ⟶ T) (t : T ⟶ W) (t' : T' ⟶ U) (u : U ⟶ W) (hu : IsEtale B S hS u.hom)
    (hu' : IsEtale B S hS u'.hom) (h : u' ≫ t = t' ≫ u) :
    extensionByZeroBaseChangeHomotopy u' t t' u hu hu' h =
      ((mateEquiv (etaleLowerShriekMapHomotopyCategoryAdjunction u hu)
        (etaleLowerShriekMapHomotopyCategoryAdjunction u' hu')).symm
        (TwoSquare.mk _ _ _ _
          ((smallEtalePullbackMapHomotopyCategoryFactorIso t' u (u' ≫ t) h.symm).hom ≫
            (smallEtalePullbackMapHomotopyCategoryFactorIso u' t (u' ≫ t) rfl).inv))) :=
  rfl

/-- For a cartesian square with `u` étale, the base change map `u'_!(t'^* M) ⟶ t^*(u_! M)` is an
isomorphism for each complex `M` of `𝒪_U`-modules. -/
theorem isIso_extensionByZeroBaseChangeHomotopy_app {T T' U W : AlgebraicSpaces B S hS}
    (u' : T' ⟶ T) (t : T ⟶ W) (t' : T' ⟶ U) (u : U ⟶ W) (sq : IsPullback u' t' t u)
    (hu : IsEtale B S hS u.hom) (hu' : IsEtale B S hS u'.hom)
    (M : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS U))
      (ComplexShape.up ℤ)) :
    IsIso ((extensionByZeroBaseChangeHomotopy u' t t' u hu hu' sq.w).app M) := by
  have hβ := isIso_extensionByZeroBaseChangeModules u' t t' u sq hu hu'
  have key := Adjunction.isIso_mateEquiv_symm_app_of_eq_mapHomotopyCategory
    (E := etaleExtensionByZero B S hS u hu) (R := etaleRestriction B S hS u hu)
    (E' := etaleExtensionByZero B S hS u' hu') (R' := etaleRestriction B S hS u' hu')
    (etaleModuleLowerShriekAdjunction B S hS u hu) (etaleModuleLowerShriekAdjunction B S hS u' hu')
    (pullbackModulesIsoEtaleRestriction B S hS u hu)
    (pullbackModulesIsoEtaleRestriction B S hS u' hu')
    (RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS t')
      (smallEtaleRingedToposHom B S hS u)).symm
    (smallEtaleRingedToposHomCompTwoIso B S hS t' u).pullbackModulesIso
    (congrArg (fun m : T' ⟶ W ↦ (smallEtaleRingedToposHom B S hS m).toModulesHom.pullbackModules)
      sq.w.symm)
    (RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS u')
      (smallEtaleRingedToposHom B S hS t)).symm
    (smallEtaleRingedToposHomCompTwoIso B S hS u' t).pullbackModulesIso (ComplexShape.up ℤ)
    (congrArg (fun m : T' ⟶ W ↦
      ((smallEtaleRingedToposHom B S hS m).toModulesHom.pullbackModules).mapHomotopyCategory
        (ComplexShape.up ℤ)) sq.w.symm)
    (congrArg (fun m : T' ⟶ W ↦
      ((smallEtaleRingedToposHom B S hS m).toModulesHom.pullbackModules).mapHomotopyCategory
        (ComplexShape.up ℤ)) (rfl : u' ≫ t = u' ≫ t))
    (etaleLowerShriekMapHomotopyCategoryAdjunction u hu)
    (etaleLowerShriekMapHomotopyCategoryAdjunction u' hu') rfl rfl
    (smallEtalePullbackMapHomotopyCategoryFactorIso t' u (u' ≫ t) sq.w.symm)
    (smallEtalePullbackMapHomotopyCategoryFactorIso u' t (u' ≫ t) rfl) rfl rfl hβ M
  refine NatTrans.isIso_app_of_heq _ _ ?_ ?_ ?_ M key
  · rfl
  · rfl
  · exact heq_of_eq (extensionByZeroBaseChangeHomotopy_eq u' t t' u hu hu' sq.w)

/-- For a cartesian square of algebraic spaces with `u` étale, the base change map `u'_!(Lt'^* A) ⟶
Lt^*(u_! A)` is an isomorphism for each object `A` of `D(𝒪_U)`. -/
theorem isIso_extensionByZeroBaseChange_canonical_app_of_isPullback
    {T T' U W : AlgebraicSpaces B S hS} (u' : T' ⟶ T) (t : T ⟶ W) (t' : T' ⟶ U) (u : U ⟶ W)
    (sq : IsPullback u' t' t u) (hu : IsEtale B S hS u.hom) (hu' : IsEtale B S hS u'.hom)
    (A : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS U))) :
    IsIso (((DerivedPullbackComposition.canonical B S hS).extensionByZeroBaseChange u' t t' u hu
      hu' sq.w).app A) := by
  obtain ⟨N, hN⟩ := HomotopyCategory.quotient_obj_surjective (DerivedCategory.Qh.objPreimage A)
  obtain ⟨K, g, hg, hK, hEK⟩ := exists_quasiIso_isKFlat_extensionByZero u hu N
  let M := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K
  have : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map g)) :=
    Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso _ _) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff g).mpr hg)
  let e : DerivedCategory.Qh.obj M ≅ A :=
    asIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map g)) ≪≫
      eqToIso (congrArg DerivedCategory.Qh.obj hN) ≪≫ DerivedCategory.Qh.objObjPreimageIso A
  rw [← NatTrans.isIso_app_iff_of_iso _ e]
  have : IsIso ((smallEtaleDerivedModulePullbackComparison' t').app M) :=
    open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom in
    isIso_derivedPullbackComparison_app_isKFlat (smallEtaleRingedToposHom B S hS t') M hK
  have : IsIso ((smallEtaleDerivedModulePullbackComparison' t).app
      (((etaleExtensionByZero B S hS u hu).mapHomotopyCategory (ComplexShape.up ℤ)).obj M)) :=
    open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom in
    isIso_derivedPullbackComparison_app_isKFlat (smallEtaleRingedToposHom B S hS t) _ hEK
  have := isIso_extensionByZeroBaseChangeHomotopy_app u' t t' u sq hu hu' M
  exact isIso_extensionByZeroBaseChange_canonical_app u' t t' u hu hu' sq.w M

end AlgebraicGeometry.Space
