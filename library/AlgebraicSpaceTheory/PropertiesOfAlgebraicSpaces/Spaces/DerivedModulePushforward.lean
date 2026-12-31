/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedModulePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.Injectives.KInjective.FunctorialResolution

/-!
# The unbounded derived direct image of modules on an algebraic space

Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S`. The direct image of modules on the small
étale sites has a right derived functor `Rf_*` on the whole unbounded derived category of
`𝒪_X`-modules, and K-injective complexes compute it. The reason is that the `𝒪_X`-modules form a
Grothendieck abelian category, so that every complex has a K-injective resolution (Stacks 079P).

## Main results

* `AlgebraicGeometry.Space.isGrothendieckAbelian_modules`: the modules on an algebraic space form a
  Grothendieck abelian category.
* `AlgebraicGeometry.Space.exists_quasiIso_isKInjective_modules`: K-injective resolutions.
* `AlgebraicGeometry.Space.hasRightDerivedFunctor_modulePushforward`: the existence of `Rf_*`.
* `AlgebraicGeometry.Space.isIso_app_of_isKInjective_modulePushforward`: a K-injective complex
  computes `Rf_*`.

## References

* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The modules on the small étale site of an algebraic space form a Grothendieck abelian category.
It is not an instance: the instance `EssentiallySmall (smallEtaleRingedSite B S hS F hF).C` that it
needs would be found in a form other lemmas do not unify with. -/
theorem isGrothendieckAbelian_modules (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) :
    IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS F hF) := by
  have hes : EssentiallySmall.{u} (smallEtaleRingedSite B S hS F hF).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS F)
    infer_instance
  exact SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _

/-- Every complex of modules on an algebraic space has a quasi-isomorphism to a K-injective complex.
This is Stacks 079P for these modules. -/
theorem exists_quasiIso_isKInjective_modules (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (K : CochainComplex (Modules.{u, u} B S hS F hF) ℤ) :
    ∃ (I : CochainComplex (Modules.{u, u} B S hS F hF) ℤ) (g : K ⟶ I),
      I.IsKInjective ∧ QuasiIso g := by
  have hgr : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS F hF) :=
    isGrothendieckAbelian_modules B S hS F hF
  obtain ⟨R⟩ := DCAG.Injectives.exists_functorial_quasiIso_isKInjective.{u}
    (Modules.{u, u} B S hS F hF)
  exact ⟨R.functor.obj K, R.inclusion.app K, R.isKInjective K, R.quasiIso K⟩

variable {X Y : AlgebraicSpaces B S hS}

/-- The direct image of modules along a morphism of algebraic spaces has a pointwise right derived
functor on the unbounded derived category. -/
theorem hasPointwiseRightDerivedFunctor_modulePushforward (f : X ⟶ Y)
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS Y.1 Y.2)] :
    ((modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      u + 1, u + 1, u + 1, u + 1, u + 1, u + 1} _
    (exists_quasiIso_isKInjective_modules B S hS X.1 X.2)).1

/-- The direct image of modules along a morphism of algebraic spaces has a right derived functor
`Rf_*` on the unbounded derived category. -/
theorem hasRightDerivedFunctor_modulePushforward (f : X ⟶ Y)
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS Y.1 Y.2)] :
    ((modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) :=
  have := hasPointwiseRightDerivedFunctor_modulePushforward B S hS f
  Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

/-- For every right derived functor `RF` of the direct image, with comparison `α`, and every
K-injective complex `I` the morphism `f_* I ⟶ RF(I)` is an isomorphism. -/
theorem isIso_app_of_isKInjective_modulePushforward (f : X ⟶ Y)
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS Y.1 Y.2)]
    {D : Type (u + 1)} [Category.{u + 1} D]
    (L : HomotopyCategory (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ) ⥤ D)
    [L.IsLocalization
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    (RF : D ⥤ DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ L ⋙ RF)
    [RF.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    (I : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) (hI : I.IsKInjective) :
    IsIso (α.app ((HomotopyCategory.quotient (Modules.{u, u} B S hS X.1 X.2)
      (ComplexShape.up ℤ)).obj I)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      u + 1, u + 1, u + 1, u + 1, u + 1, u + 1} _
    (exists_quasiIso_isKInjective_modules B S hS X.1 X.2)).2 L RF α I hI

end AlgebraicGeometry.Space
