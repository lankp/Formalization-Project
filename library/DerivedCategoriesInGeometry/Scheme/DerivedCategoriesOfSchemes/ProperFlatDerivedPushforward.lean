/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatFibreEulerCharacteristic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatModuleDirectImage

/-!
# Cohomology and base change for a module flat over the base

Let `f : X ⟶ S` be a proper morphism of finite presentation and `ℱ` an `𝒪_X`-module of finite
presentation, flat over `S`. Then `Rf_*ℱ` is perfect and its formation commutes with base change.

## Main definitions

* `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.derivedPushforwardModule`: the object
  `Rf_*ℱ` of `D(𝒪_S)`.
* `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.PerfectDerivedPushforward`,
  `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.BaseChangeDerivedPushforward`: the two
  statements for all such pairs.

## Main results

* `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.perfectDerivedPushforward`,
  `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.baseChangeDerivedPushforward`: they hold.

## References

* [Stacks Project, Tag 0B91](https://stacks.math.columbia.edu/tag/0B91)
* [Stacks Project, Tag 0B9T](https://stacks.math.columbia.edu/tag/0B9T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward)

universe u

namespace AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

attribute [local instance] HasDerivedCategory.standard

/-- The object `Rf_*F` of `D(𝒪_S)`, for an `𝒪_X`-module `F` placed in degree zero. -/
abbrev derivedPushforwardModule {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) :
    DerivedCategory S.Modules :=
  (derivedPushforward f.toLRSHom.toShHom).obj
    ((DerivedCategory.singleFunctor X.Modules 0).obj F)

/-- The statement that `Rf_*F` is perfect for every proper morphism `f : X ⟶ S` of finite
presentation and every `𝒪_X`-module `F` of finite presentation, flat over `S`. -/
def PerfectDerivedPushforward : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), FinitePresentation f → IsProper f →
    ∀ F : X.Modules, F.IsFinitePresentation → IsFlatOver f.toLRSHom.toShHom F →
      RingedSpace.IsPerfect.{u, u + 1} (X := S.toRingedSpace) (derivedPushforwardModule f F)

/-- The statement that `Lg^*Rf_*F ≅ Rf'_*(g')^*F` for every Cartesian square `X' = X ×_S S'` with
`f : X ⟶ S` proper of finite presentation and every `𝒪_X`-module `F` of finite presentation, flat
over `S`. -/
def BaseChangeDerivedPushforward : Prop :=
  ∀ {X S X' S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (f' : X' ⟶ S') (g' : X' ⟶ X),
    IsPullback g' f' f g → FinitePresentation f → IsProper f →
    ∀ F : X.Modules, F.IsFinitePresentation → IsFlatOver f.toLRSHom.toShHom F →
      Nonempty ((derivedPullback g.toLRSHom.toShHom).obj (derivedPushforwardModule f F) ≅
        derivedPushforwardModule f' ((Scheme.Modules.pullback g').obj F))

/-- **[Stacks, Tag 0B91] (2), perfectness.**  The derived direct image of a module of finite
presentation, flat over the base, along a proper morphism of finite presentation is perfect. -/
theorem perfectDerivedPushforward : PerfectDerivedPushforward.{u} := fun f hfp hf F hF hflat ↦
  isPerfect_derivedPushforward_singleFunctor_of_isProper f hfp hf F hF hflat

/-- **[Stacks, Tag 0B91] (2), base change.**  The derived direct image of a module of finite
presentation, flat over the base, along a proper morphism of finite presentation commutes with base
change. -/
theorem baseChangeDerivedPushforward : BaseChangeDerivedPushforward.{u} := by
  intro X S X' S' f g f' g' hsq _ _ F hF hflat
  have := hF
  exact nonempty_derivedPullback_derivedPushforward_singleFunctor_iso hsq F
    (SheafOfModules.isQuasicoherent_of_isFinitePresentation F) hflat

end AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
