/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedPushforwardBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness

/-!
# The derived direct image along a morphism of algebraic spaces is left t-exact

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf site
`B`. The unbounded derived direct image `Rf_*` carries `D^{≥ n}(𝒪_X)` into `D^{≥ n}(𝒪_Y)`: an object
of `D(𝒪_X)` with no cohomology below degree `n` has derived direct image with no cohomology below
degree `n`.

This is the boundedness from below in Stacks 08GK, for every `f`.

## Main results

* `AlgebraicGeometry.Space.isGE_derivedModulePushforward_obj`: `Rf_*` is left t-exact.
* `AlgebraicGeometry.Space.isZero_homology_derivedModulePushforward_obj`: the same, read as
  vanishing of the cohomology sheaves of `Rf_*E` below a bound of `E`.
* `AlgebraicGeometry.Space.isZero_homology_derivedModulePushforward_single`: the case of a module
  placed in degree zero, where the vanishing is in all negative degrees.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] isGrothendieckAbelian_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Y : AlgebraicSpaces B S hS}

/-- **Left t-exactness of the derived direct image.** If an object `E` of `D(𝒪_X)` has no cohomology
below degree `n`, then `Rf_*E` has no cohomology below degree `n`. -/
theorem isGE_derivedModulePushforward_obj (f : X ⟶ Y)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (n : ℤ) (hE : E.IsGE n) :
    ((DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj E).IsGE n :=
  have := hE
  DCAG.DerivedFunctor.isGE_totalRightDerived_obj (modulePushforward B S hS f) E n

/-- The cohomology sheaves of `Rf_*E` vanish in every degree below a degree below which the
cohomology sheaves of `E` vanish. -/
theorem isZero_homology_derivedModulePushforward_obj (f : X ⟶ Y)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (n : ℤ) (hE : E.IsGE n)
    (q : ℤ) (hq : q < n) :
    IsZero ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) q).obj
      ((DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj E)) :=
  have := hE
  DCAG.DerivedFunctor.isZero_homology_totalRightDerived_obj
    (modulePushforward B S hS f) E n q hq

/-- The cohomology sheaves of the derived direct image of an `𝒪_X`-module placed in degree zero
vanish in every negative degree. -/
theorem isZero_homology_derivedModulePushforward_single (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) (q : ℤ) (hq : q < 0) :
    IsZero ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) q).obj
      ((DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)).obj
        ((DerivedCategory.singleFunctor (Modules.{u, u} B S hS X.1 X.2) 0).obj F))) :=
  isZero_homology_derivedModulePushforward_obj B S hS f _ 0 inferInstance q hq

end AlgebraicGeometry.Space

end
