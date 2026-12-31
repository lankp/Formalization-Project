/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedBaseChangeUnderived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZeroExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAbelianExtensionByZeroCounit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAbelianExtensionByZeroStalkMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Preliminaries.Categories.Adjunction.BaseChangeSquareComparison
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionBaseChange

/-!
# The derived base change map and the base change map of modules

Let `g' ≫ f = f' ≫ g` be a commutative square of algebraic spaces with `g` and `g'` étale. At a
K-injective complex the derived base change map `Lg^* Rf_* K ⟶ Rf'_* L(g')^* K` is computed by the
base change map `g^* f_* ⟶ f'_* (g')^*` of complexes of modules.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleUnderivedPullbackCompIso`,
  `AlgebraicGeometry.Space.smallEtaleUnderivedPullbackSquareIso`: the composites of the pullbacks of
  complexes around the square.
* `AlgebraicGeometry.Space.smallEtaleUnderivedBaseChangeMap`: the base change map of complexes of
  modules.
* `AlgebraicGeometry.Space.smallEtaleModuleBaseChangeMap`: the base change map of modules.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_hom_app_comparison`: the
  composition law of derived pullbacks is induced by that of pullbacks of complexes.
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedModulePullbackComparison_app_of_isEtale`,
  `AlgebraicGeometry.Space.isKInjective_pullbackModules_of_isEtale`: for `a` étale, `La^* = a^*`,
  and `a^*` preserves K-injective complexes.
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isIso_underived`: if the base
  change map of complexes is invertible, then so is the derived one.

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 07A7](https://stacks.math.columbia.edu/tag/07A7)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 0FPI](https://stacks.math.columbia.edu/tag/0FPI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom
open DCAG.Cohomology.DerivedPushforward (derivedPushforward pullbackMapHomotopy
  pushforwardOnHomotopy sourceQuasiIso pushforwardMapHomotopy pullbackAdjPushforwardMapHomotopy)

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Comparisons

variable {X Y Z : AlgebraicSpaces B S hS}

/-- The pullback of complexes of modules along a morphism of algebraic spaces, on the homotopy
categories. -/
abbrev smallEtalePullbackMapHomotopy (f : X ⟶ Y) :
    HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
        (ComplexShape.up ℤ) ⥤
      HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
        (ComplexShape.up ℤ) :=
  pullbackMapHomotopy (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposHom B S hS f)

/-- The direct image of complexes of modules along a morphism of algebraic spaces, on the homotopy
categories. -/
abbrev smallEtalePushforwardMapHomotopy (f : X ⟶ Y) :
    HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
        (ComplexShape.up ℤ) ⥤
      HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
        (ComplexShape.up ℤ) :=
  pushforwardMapHomotopy (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

/-- The adjunction `f^* ⊣ f_*` on the homotopy categories. -/
abbrev smallEtaleMapHomotopyAdjunction (f : X ⟶ Y) :
    smallEtalePullbackMapHomotopy B S hS f ⊣ smallEtalePushforwardMapHomotopy B S hS f :=
  pullbackAdjPushforwardMapHomotopy (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

/-- The composite of the pullbacks of complexes along `g` and `f` is the pullback along `f ≫ g`. -/
def smallEtaleUnderivedPullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtalePullbackMapHomotopy B S hS g ⋙
        smallEtalePullbackMapHomotopy B S hS f ≅
      smallEtalePullbackMapHomotopy B S hS (f ≫ g) :=
  haveI := RingedToposHom.pullbackModules_additive (smallEtaleRingedToposHomComp B S hS f g)
  haveI := RingedToposHom.pullbackModules_additive (smallEtaleRingedToposHom B S hS (f ≫ g))
  pullbackMapHomotopyCompIso (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (Z := smallEtaleRingedTopos B S hS Z)
      (smallEtaleRingedToposHom B S hS f) (smallEtaleRingedToposHom B S hS g) ≪≫
    DCAG.Homology.mapHomotopyCategoryIso (pullbackModulesCompTransport B S hS f g)
      (ComplexShape.up ℤ)

/-- The isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` is induced, through the comparisons `Lf^* ⟶ f^*`, by
the one for complexes. -/
theorem smallEtaleDerivedModulePullbackCompIso_hom_app_comparison (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))
      (ComplexShape.up ℤ)) :
    (smallEtaleDerivedModulePullbackCompIso B S hS f g).hom.app (DerivedCategory.Qh.obj M) ≫
        (smallEtaleDerivedModulePullbackComparison B S hS (f ≫ g)).app M =
      (smallEtaleDerivedModulePullback B S hS f).map
          ((smallEtaleDerivedModulePullbackComparison B S hS g).app M) ≫
        (smallEtaleDerivedModulePullbackComparison B S hS f).app
          ((smallEtalePullbackMapHomotopy B S hS g).obj M) ≫
        DerivedCategory.Qh.map ((smallEtaleUnderivedPullbackCompIso B S hS f g).hom.app M) := by
  rw [smallEtaleDerivedModulePullbackCompIso, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  have h := derivedPullbackCompComparison_app_comp_isoOfPullbackModulesIso_comparison_app
    (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
    (Z := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHom B S hS f)
    (smallEtaleRingedToposHom B S hS g) (pullbackModulesCompTransport B S hS f g) M
  have e := derivedPullbackCompIso_hom (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y)
    (Z := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHom B S hS f)
    (smallEtaleRingedToposHom B S hS g)
  rw [e, smallEtaleUnderivedPullbackCompIso]
  refine h.trans ?_
  congr 2

/-- Equal morphisms of algebraic spaces have isomorphic pullbacks of complexes. -/
def smallEtaleUnderivedPullbackCongr {f f' : X ⟶ Y} (h : f = f') :
    smallEtalePullbackMapHomotopy B S hS f ≅
      smallEtalePullbackMapHomotopy B S hS f' :=
  eqToIso (congrArg (smallEtalePullbackMapHomotopy B S hS) h)

/-- The counit of `Lf^* ⊣ Rf_*` is induced, through `Lf^* ⟶ f^*` and `f_* ⟶ Rf_*`, by the counit of
`f^* ⊣ f_*`. -/
theorem smallEtaleDerivedModuleAdjunction_counit_fac (f : X ⟶ Y)
    (K : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
      (ComplexShape.up ℤ)) :
    (smallEtaleDerivedModulePullback B S hS f).map
        (((pushforwardOnHomotopy (X := smallEtaleRingedTopos B S hS X)
          (Y := smallEtaleRingedTopos B S hS Y)
          (smallEtaleRingedToposHom B S hS f)).totalRightDerivedUnit DerivedCategory.Qh
            (sourceQuasiIso (smallEtaleRingedTopos B S hS X))).app K) ≫
        (smallEtaleDerivedModuleAdjunction B S hS f).counit.app (DerivedCategory.Qh.obj K) =
      (smallEtaleDerivedModulePullbackComparison B S hS f).app
          ((smallEtalePushforwardMapHomotopy B S hS f).obj K) ≫
        DerivedCategory.Qh.map ((smallEtaleMapHomotopyAdjunction B S hS f).counit.app K) :=
  derivedAdjunction_counit_fac (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f) K

end Comparisons

section Etale

variable {X Y : AlgebraicSpaces B S hS}

/-- For `a` étale, the pullback of modules along the morphism of small étale ringed topoi of `a` is
étale restriction. -/
private def pullbackModulesIsoEtaleModulePullback (a : X ⟶ Y) (ha : IsEtale B S hS a.hom) :
    DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
      (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS a).toModulesHom ≅
    etaleModulePullback.{u, u} B S hS a ha :=
  pullbackModulesIsoModulePullback B S hS a ≪≫ modulePullbackIsoEtaleModulePullback B S hS a ha

/-- The pullback of modules along an étale morphism of algebraic spaces is left exact. -/
theorem preservesFiniteLimits_pullbackModules_of_isEtale (a : X ⟶ Y) (ha : IsEtale B S hS a.hom) :
    PreservesFiniteLimits (DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
      (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS a).toModulesHom) :=
  @preservesFiniteLimits_of_natIso _ _ _ _ _ _
    (pullbackModulesIsoEtaleModulePullback B S hS a ha).symm
    (preservesFiniteLimits_etaleModulePullback B S hS a ha)

/-- For an étale morphism `a` of algebraic spaces, the comparison `La^* ⟶ a^*` is an isomorphism. -/
theorem isIso_smallEtaleDerivedModulePullbackComparison_app_of_isEtale (a : X ⟶ Y)
    (ha : IsEtale B S hS a.hom)
    (M : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
      (ComplexShape.up ℤ)) :
    IsIso ((smallEtaleDerivedModulePullbackComparison B S hS a).app M) :=
  have := preservesFiniteLimits_pullbackModules_of_isEtale B S hS a ha
  isIso_derivedPullbackComparison_app (smallEtaleRingedToposHom B S hS a) ⊤
    (hasResolutions_top (Y := smallEtaleRingedTopos B S hS Y))
    (pullbackInvertsQuasiIso_top (smallEtaleRingedToposHom B S hS a)) M trivial

/-- The pullback of complexes along an étale morphism of algebraic spaces preserves K-injective
complexes. -/
theorem isKInjective_pullbackModules_of_isEtale (a : X ⟶ Y) (ha : IsEtale B S hS a.hom)
    (I : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ)
    (hI : I.IsKInjective) :
    CochainComplex.IsKInjective (((DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
      (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
      (smallEtaleRingedToposHom B S hS a).toModulesHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) :=
  let F := DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
    (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS a).toModulesHom
  let G : type_of% F := etaleModulePullback.{u, u} B S hS a ha
  have : G.Additive := etaleModulePullback_additive B S hS a ha
  let e : F ≅ G := pullbackModulesIsoEtaleModulePullback B S hS a ha
  have : CochainComplex.IsKInjective ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    isKInjective_etaleModulePullback B S hS a ha (etaleModuleLowerShriekAdjunction B S hS a ha) I hI
  CochainComplex.isKInjective_of_iso
    ((NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).symm.app I)

end Etale

section BaseChange

variable {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
  (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)

/-- For a commutative square `g' ≫ f = f' ≫ g`, the composite of the pullbacks of complexes along
`f` and `g'` is the pullback along `f' ≫ g`. -/
def smallEtaleUnderivedPullbackSquareIso :
    smallEtalePullbackMapHomotopy B S hS f ⋙
        smallEtalePullbackMapHomotopy B S hS g' ≅
      smallEtalePullbackMapHomotopy B S hS (f' ≫ g) :=
  smallEtaleUnderivedPullbackCompIso B S hS g' f ≪≫ smallEtaleUnderivedPullbackCongr B S hS w

/-- The comparison of derived pullbacks around the square is the composition law followed by the
transport along `g' ≫ f = f' ≫ g`. -/
theorem smallEtaleDerivedPullbackSquareIso_eq :
    smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' w =
      smallEtaleDerivedModulePullbackCompIso B S hS g' f ≪≫
        smallEtaleDerivedModulePullbackCongr B S hS w := rfl

/-- The comparison of pullbacks of complexes around the square is the composition law followed by
the transport along `g' ≫ f = f' ≫ g`. -/
theorem smallEtaleUnderivedPullbackSquareIso_eq :
    smallEtaleUnderivedPullbackSquareIso B S hS f g f' g' w =
      smallEtaleUnderivedPullbackCompIso B S hS g' f ≪≫
        smallEtaleUnderivedPullbackCongr B S hS w := rfl

/-- The morphisms in `smallEtaleDerivedPullbackSquareIso_eq`. -/
theorem smallEtaleDerivedPullbackSquareIso_hom :
    (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' w).hom =
      (smallEtaleDerivedModulePullbackCompIso B S hS g' f).hom ≫
        (smallEtaleDerivedModulePullbackCongr B S hS w).hom := rfl

/-- The base change map `g^* f_* K ⟶ f'_* (g')^* K` of complexes of modules, on the homotopy
categories, for a commutative square of algebraic spaces. -/
abbrev smallEtaleUnderivedBaseChangeMap
    (K : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
      (ComplexShape.up ℤ)) :=
  DCAG.CategoryTheory.BaseChange.map
    (smallEtaleMapHomotopyAdjunction B S hS f)
    (smallEtaleMapHomotopyAdjunction B S hS f')
    (smallEtaleUnderivedPullbackCompIso B S hS f' g)
    (smallEtaleUnderivedPullbackSquareIso B S hS f g f' g' w) K

/-- The base change map `g^* f_* M ⟶ f'_* (g')^* M` of modules on the small étale ringed topoi, for
a commutative square of algebraic spaces. -/
abbrev smallEtaleModuleBaseChangeMap
    (M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  DCAG.CategoryTheory.BaseChange.map
    (RingedToposHom.pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f))
    (RingedToposHom.pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X')
      (Y := smallEtaleRingedTopos B S hS Y') (smallEtaleRingedToposHom B S hS f'))
    ((RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS f')
        (smallEtaleRingedToposHom B S hS g)).symm ≪≫ pullbackModulesCompTransport B S hS f' g)
    (((RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS g')
        (smallEtaleRingedToposHom B S hS f)).symm ≪≫ pullbackModulesCompTransport B S hS g' f) ≪≫
      eqToIso (congrArg (fun k : X' ⟶ Y ↦
        DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
          (X := smallEtaleRingedTopos B S hS X') (Y := smallEtaleRingedTopos B S hS Y)
          (smallEtaleRingedToposHom B S hS k).toModulesHom) w)) M

/-- The base change map of complexes is invertible if the base change map of every module is. -/
theorem isIso_smallEtaleUnderivedBaseChangeMap_of_isIso
    (hiso : ∀ M, IsIso (smallEtaleModuleBaseChangeMap B S hS f g f' g' w M))
    (K : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
      (ComplexShape.up ℤ)) :
    IsIso (smallEtaleUnderivedBaseChangeMap B S hS f g f' g' w K) :=
  have := RingedToposHom.pullbackModules_additive (smallEtaleRingedToposHomComp B S hS f' g)
  have := RingedToposHom.pullbackModules_additive (smallEtaleRingedToposHomComp B S hS g' f)
  DCAG.CategoryTheory.BaseChange.isIso_map_mapHomotopyCategory
    (fun k : X' ⟶ Y ↦ DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS X') (Y := smallEtaleRingedTopos B S hS Y)
        (smallEtaleRingedToposHom B S hS k).toModulesHom) w
    (RingedToposHom.pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f))
    (RingedToposHom.pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X')
      (Y := smallEtaleRingedTopos B S hS Y') (smallEtaleRingedToposHom B S hS f'))
    (RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS f')
        (smallEtaleRingedToposHom B S hS g)).symm (pullbackModulesCompTransport B S hS f' g)
    (RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS g')
        (smallEtaleRingedToposHom B S hS f)).symm (pullbackModulesCompTransport B S hS g' f)
    hiso K

/-- The unit `f_* ⟶ Rf_*` of the derived direct image. -/
private abbrev smallEtaleDerivedPushforwardUnit {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :=
  (pushforwardOnHomotopy (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)).totalRightDerivedUnit
      DerivedCategory.Qh (sourceQuasiIso (smallEtaleRingedTopos B S hS X))

/-- The derived base change map is invertible at a K-injective complex if the base change map of
complexes is. -/
private theorem isIso_smallEtaleDerivedBaseChangeMap_of_isKInjective (hg : IsEtale B S hS g.hom)
    (hg' : IsEtale B S hS g'.hom)
    (I : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    (hI : I.IsKInjective) (h₅ : IsIso (smallEtaleUnderivedBaseChangeMap B S hS f g f' g' w
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))) := by
  let I₀ := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I
  have h₁ : IsIso ((smallEtaleDerivedPushforwardUnit B S hS f).app I₀) :=
    DCAG.Cohomology.UnboundedComplexes.isIso_app_of_isKInjective _ DerivedCategory.Qh _ _ I hI
  have h₂ : IsIso ((smallEtaleDerivedPushforwardUnit B S hS f').app
      ((smallEtalePullbackMapHomotopy B S hS g').obj I₀)) :=
    DCAG.Cohomology.UnboundedComplexes.isIso_app_of_isKInjective _ DerivedCategory.Qh _ _ _
      (isKInjective_pullbackModules_of_isEtale B S hS g' hg' I hI)
  have h₃ := isIso_smallEtaleDerivedModulePullbackComparison_app_of_isEtale B S hS g' hg' I₀
  have h₄ := isIso_smallEtaleDerivedModulePullbackComparison_app_of_isEtale B S hS g hg
    ((smallEtalePushforwardMapHomotopy B S hS f).obj I₀)
  exact DCAG.CategoryTheory.BaseChange.isIso_map_of_isIso_twoSquare_eq
    (smallEtaleMapHomotopyAdjunction B S hS f) (smallEtaleMapHomotopyAdjunction B S hS f')
    (smallEtaleDerivedModuleAdjunction B S hS f) (smallEtaleDerivedModuleAdjunction B S hS f')
    _ _ _ _ (smallEtaleDerivedPushforwardUnit B S hS f) (smallEtaleDerivedPushforwardUnit B S hS f')
    (fun f ↦ smallEtaleDerivedModulePullback B S hS f) (smallEtalePullbackMapHomotopy B S hS)
    (fun f ↦ smallEtaleDerivedModulePullbackComparison B S hS f) w
    (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (smallEtaleDerivedModulePullbackCompIso B S hS g' f)
    (smallEtaleUnderivedPullbackCompIso B S hS f' g)
    (smallEtaleUnderivedPullbackCompIso B S hS g' f)
    (smallEtaleDerivedModuleAdjunction_counit_fac B S hS f)
    (smallEtaleDerivedModuleAdjunction_counit_fac B S hS f')
    (smallEtaleDerivedModulePullbackCompIso_hom_app_comparison B S hS f' g)
    (smallEtaleDerivedModulePullbackCompIso_hom_app_comparison B S hS g' f) I₀ h₁ h₃ h₄ h₅ h₂

/-- The derived base change map of a commutative square of algebraic spaces with `g` and `g'` étale
is invertible if the base change map of complexes of modules is. -/
theorem isIso_smallEtaleDerivedBaseChangeMap_of_isIso_underived (hg : IsEtale B S hS g.hom)
    (hg' : IsEtale B S hS g'.hom)
    (hβ : ∀ K, IsIso (smallEtaleUnderivedBaseChangeMap B S hS f g f' g' w K))
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w K) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := DCAG.Cohomology.UnboundedComplexes.exists_isKInjective_iso
    DerivedCategory.Qh K
  exact (DCAG.CategoryTheory.BaseChange.isIso_map_iff_of_iso _ _ _ _ e).1
    (isIso_smallEtaleDerivedBaseChangeMap_of_isKInjective B S hS f g f' g' w hg hg' I hI (hβ _))

end BaseChange

end AlgebraicGeometry.Space
