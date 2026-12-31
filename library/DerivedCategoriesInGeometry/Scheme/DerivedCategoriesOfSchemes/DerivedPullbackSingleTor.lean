/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedPullbackSingleTor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBaseChange
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackSingleTorVanishing
public import SchemeTheory.Divisors.PerfectHomomorphism

/-!
# The derived pullback of a module under Tor vanishing

Let `f : X ⟶ Y` be a morphism of ringed spaces and `ℳ` an `𝒪_Y`-module with
`Tor_n^{𝒪_{Y,f(x)}}(𝒪_{X,x}, ℳ_{f(x)}) = 0` for all `x ∈ X` and `n > 0`. Then `Lf^*ℳ ⟶ f^*ℳ` is an
isomorphism.

## Main results

* `DCAG.Cohomology.PullbackSingleTor.isIso_derivedToOrdinaryPullbackSingle_of_stalkTorVanishing`:
  this statement.

## References

* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.AlgebraicGeometry.TopDegreeBaseChange

universe u

namespace DCAG.Cohomology.PullbackSingleTor

attribute [local instance] HasDerivedCategory.standard

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y)

/-- If the positive Tor modules of the stalks of `ℳ` over the local rings of `X` vanish, the
comparison `Lf^*ℳ ⟶ f^*ℳ` is an isomorphism. -/
theorem isIso_derivedToOrdinaryPullbackSingle_of_stalkTorVanishing
    {ℳ : SheafOfModules.{u} (structureSheafRing Y)} (hTor : StalkTorVanishing f ℳ) :
    IsIso (derivedToOrdinaryPullbackSingle f ℳ 0) :=
  AlgebraicGeometry.isIso_derivedToOrdinaryPullbackSingle f ℳ 0
    (isIso_derivedPullbackComparison_app_single_of_stalkTorVanishing f hTor)

/-! ### The pushed-forward structure sheaf of [Stacks, Tag 08IB] -/

section Pushforward

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)

/-- The comparison `Lf^*(g_*𝒪_{S'}) ⟶ f^*(g_*𝒪_{S'})` is an isomorphism if the positive Tor modules
of the stalks of `g_*𝒪_{S'}` over the local rings of `X` vanish. -/
theorem isIso_derivedToOrdinaryPullbackSingle_pushforward_unit
    (hTor : StalkTorVanishing f.toLRSHom.toShHom
      ((Scheme.Modules.pushforward g).obj (SheafOfModules.unit S'.ringCatSheaf))) :
    IsIso (derivedToOrdinaryPullbackSingle f.toLRSHom.toShHom
      ((Scheme.Modules.pushforward g).obj (SheafOfModules.unit S'.ringCatSheaf)) 0) :=
  isIso_derivedToOrdinaryPullbackSingle_of_stalkTorVanishing f.toLRSHom.toShHom hTor

end Pushforward

end DCAG.Cohomology.PullbackSingleTor
