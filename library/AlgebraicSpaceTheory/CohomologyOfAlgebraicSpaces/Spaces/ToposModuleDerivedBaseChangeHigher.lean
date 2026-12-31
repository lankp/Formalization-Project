/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ToposModuleDerivedBaseChangeHigher.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModulesHasDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ToposModuleDerivedBaseChangeMap

/-!
# The base change map of higher direct images

For a commutative square of algebraic spaces with `g^*` and `(g')^*` exact, the base change map
`g^*Rⁱf_* ⟶ Rⁱf'_*(g')^*` is the cohomology in degree `i` of the base change map in the derived
category. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] enoughInjectives_modules

attribute [local instance] degreewiseBaseChangeHasDerivedCategory

/-- The modules on an algebraic space have injective resolutions. -/
local instance higherBaseChangeHasInjectiveResolutions (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    HasInjectiveResolutions (Modules.{u, u} B S hS F hF) :=
  hasInjectiveResolutions_modules B S hS F hF

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X X' Y Y' : AlgebraicSpaces B S hS}

/-! ### The two forms of the direct image -/

/-- The direct image of ringed topoi is the direct image of modules. -/
def toposModulePushforwardIsoModulePushforward (f : X ⟶ Y) :
    toposModulePushforward f ≅ modulePushforward B S hS f :=
  modulePushforwardIso B S hS f

/-- The higher direct images of ringed topoi are those of modules. -/
def higherDirectImageIso (f : X ⟶ Y) (i : ℕ) :
    (toposModulePushforward f).rightDerived i ≅ (modulePushforward B S hS f).rightDerived i :=
  Functor.rightDerivedIsoOfNatIso (toposModulePushforwardIsoModulePushforward f) i

/-! ### The two sides of the base change map -/

section Square

variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    [PreservesFiniteLimits (modulePullback B S hS g)]
    [PreservesFiniteColimits (modulePullback B S hS g)]
    [PreservesFiniteLimits (modulePullback B S hS g')]
    [PreservesFiniteColimits (modulePullback B S hS g')]

/-- The module `g^*Rⁱf_*𝓕` is the cohomology in degree `i` of `g^*Rf_*𝓕`, naturally in `𝓕`. -/
def higherDirectImageBaseChangeSourceIso (i : ℕ) :
    (modulePushforward B S hS f).rightDerived i ⋙ modulePullback B S hS g ≅
      DerivedCategory.Plus.singleFunctor (Modules.{u, u} B S hS X.1 X.2) 0 ⋙
        (toposModulePushforward f).rightDerivedFunctorPlus ⋙
        (modulePullback B S hS g).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor (Modules.{u, u} B S hS Y'.1 Y'.2) (i : ℤ) :=
  Functor.isoWhiskerRight (higherDirectImageIso f i).symm (modulePullback B S hS g) ≪≫
    Functor.isoWhiskerRight
        (DCAG.DerivedIndexing.rightDerivedIso (toposModulePushforward f) i)
        (modulePullback B S hS g) ≪≫
      Functor.isoWhiskerLeft
        (DerivedCategory.Plus.singleFunctor (Modules.{u, u} B S hS X.1 X.2) 0 ⋙
          (toposModulePushforward f).rightDerivedFunctorPlus)
        (DCAG.DerivedFunctor.exactRightDerivedPlusHomologyIso
          (modulePullback B S hS g) (i : ℤ)).symm

/-- The module `Rⁱf'_*(g')^*𝓕` is the cohomology in degree `i` of `Rf'_*(g')^*𝓕`, naturally in `𝓕`.
-/
def higherDirectImageBaseChangeTargetIso (i : ℕ) :
    modulePullback B S hS g' ⋙ (modulePushforward B S hS f').rightDerived i ≅
      DerivedCategory.Plus.singleFunctor (Modules.{u, u} B S hS X.1 X.2) 0 ⋙
        (modulePullback B S hS g').rightDerivedFunctorPlus ⋙
        (toposModulePushforward f').rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor (Modules.{u, u} B S hS Y'.1 Y'.2) (i : ℤ) :=
  Functor.isoWhiskerLeft (modulePullback B S hS g') (higherDirectImageIso f' i).symm ≪≫
    Functor.isoWhiskerLeft (modulePullback B S hS g')
        (DCAG.DerivedIndexing.rightDerivedIso (toposModulePushforward f') i) ≪≫
      Functor.isoWhiskerRight
        (DCAG.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso
          (modulePullback B S hS g') 0)
        ((toposModulePushforward f').rightDerivedFunctorPlus ⋙
          DerivedCategory.Plus.homologyFunctor (Modules.{u, u} B S hS Y'.1 Y'.2) (i : ℤ))

/-! ### The base change map of higher direct images -/

/-- The base change map `g^*Rⁱf_* ⟶ Rⁱf'_*(g')^*`. -/
def higherDirectImageBaseChangeMap (comm : g' ≫ f = f' ≫ g) (i : ℕ) :
    (modulePushforward B S hS f).rightDerived i ⋙ modulePullback B S hS g ⟶
      modulePullback B S hS g' ⋙ (modulePushforward B S hS f').rightDerived i :=
  (higherDirectImageBaseChangeSourceIso f g i).hom ≫
    Functor.whiskerLeft (DerivedCategory.Plus.singleFunctor (Modules.{u, u} B S hS X.1 X.2) 0)
      (Functor.whiskerRight (toposModuleDerivedBaseChangeMap f g f' g' comm)
        (DerivedCategory.Plus.homologyFunctor (Modules.{u, u} B S hS Y'.1 Y'.2) (i : ℤ))) ≫
    (higherDirectImageBaseChangeTargetIso f' g' i).inv

/-- The base change map of higher direct images at `𝓕` in terms of that of the derived category. -/
theorem higherDirectImageBaseChangeMap_app (comm : g' ≫ f = f' ≫ g) (i : ℕ)
    (𝓕 : Modules.{u, u} B S hS X.1 X.2) :
    (higherDirectImageBaseChangeMap f g f' g' comm i).app 𝓕 =
      (higherDirectImageBaseChangeSourceIso f g i).hom.app 𝓕 ≫
        (DerivedCategory.Plus.homologyFunctor
            (Modules.{u, u} B S hS Y'.1 Y'.2) (i : ℤ)).map
          ((toposModuleDerivedBaseChangeMap f g f' g' comm).app
            ((DerivedCategory.Plus.singleFunctor
              (Modules.{u, u} B S hS X.1 X.2) 0).obj 𝓕)) ≫
        (higherDirectImageBaseChangeTargetIso f' g' i).inv.app 𝓕 := by
  simp only [higherDirectImageBaseChangeMap, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]

/-- The map `g^*Rⁱf_*𝓕 ⟶ Rⁱf'_*(g')^*𝓕` is an isomorphism if and only if the cohomology in degree
`i` of `g^*Rf_*𝓕 ⟶ Rf'_*(g')^*𝓕` is one. -/
theorem isIso_higherDirectImageBaseChangeMap_app_iff (comm : g' ≫ f = f' ≫ g) (i : ℕ)
    (𝓕 : Modules.{u, u} B S hS X.1 X.2) :
    IsIso ((higherDirectImageBaseChangeMap f g f' g' comm i).app 𝓕) ↔
      IsIso ((DerivedCategory.Plus.homologyFunctor
          (Modules.{u, u} B S hS Y'.1 Y'.2) (i : ℤ)).map
        ((toposModuleDerivedBaseChangeMap f g f' g' comm).app
          ((DerivedCategory.Plus.singleFunctor
            (Modules.{u, u} B S hS X.1 X.2) 0).obj 𝓕))) := by
  rw [higherDirectImageBaseChangeMap_app, isIso_comp_left_iff, isIso_comp_right_iff]

/-- If `g^*Rf_*𝓕 ⟶ Rf'_*(g')^*𝓕` is an isomorphism, then so is `g^*Rⁱf_*𝓕 ⟶ Rⁱf'_*(g')^*𝓕` for every
`i`. -/
theorem isIso_higherDirectImageBaseChangeMap_app (comm : g' ≫ f = f' ≫ g)
    (𝓕 : Modules.{u, u} B S hS X.1 X.2)
    (h𝓕 : IsIso ((toposModuleDerivedBaseChangeMap f g f' g' comm).app
      ((DerivedCategory.Plus.singleFunctor (Modules.{u, u} B S hS X.1 X.2) 0).obj 𝓕)))
    (i : ℕ) :
    IsIso ((higherDirectImageBaseChangeMap f g f' g' comm i).app 𝓕) := by
  rw [isIso_higherDirectImageBaseChangeMap_app_iff]
  exact Functor.map_isIso _ _

end Square

end AlgebraicGeometry.Space
