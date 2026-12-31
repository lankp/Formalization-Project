/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/PerfectFibreBands.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Basic

/-!
# The derived direct image of an integral transform is exact

For schemes `X` and `Y` over `S` the functor `R pr_{2,*}` from `D(𝒪_{X ×_S Y})` to `D(𝒪_Y)`, by
which integral transforms are defined, commutes with shifts and is triangulated.

## Main definitions

* `AlgebraicGeometry.commShift_pushforward`: the compatibility with shifts, a local instance.

## Main results

* `AlgebraicGeometry.isTriangulated_pushforward`: the functor is triangulated.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG Set TopologicalSpace

namespace AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

section Bands

open CategoryTheory.Pretriangulated RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward derivedPushforwardUnit)

/-- The functor `R pr_{2,*}` commutes with shifts, as the right adjoint of `L pr_2^*` does. -/
local instance commShift_pushforward : (fourierMukaiPushforward f g).CommShift ℤ :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardCommShift
    (Limits.pullback.snd f g).toLRSHom.toShHom

/-- The functor `R pr_{2,*}` is triangulated. -/
local instance isTriangulated_pushforward : (fourierMukaiPushforward f g).IsTriangulated :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward_isTriangulated
    (Limits.pullback.snd f g).toLRSHom.toShHom

end Bands

end AlgebraicGeometry
