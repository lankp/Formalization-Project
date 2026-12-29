/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatPerfection/Assembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatPerfection.Descent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatFibreEulerCharacteristic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatUntensoredBaseChangeCartesian
import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LocalPerfectness
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback

/-!
# The derived direct image of a flat module along a proper morphism of finite presentation

Let `f : X ⟶ S` be a proper morphism of finite presentation and `ℱ` an `𝒪_X`-module of finite
presentation, flat over `S`. Then `Rf_*ℱ` is a perfect object of `D(𝒪_S)`. This is the
perfection half of [Stacks, Tag 0B91] (2), the Prop
`AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.PerfectDerivedPushforward`.

The proof is the source's, through [Stacks, Tag 0A1H]. Perfectness is local on `S`
([Stacks, Tag 08CR]) and derived direct image commutes with restriction to an open of `S`
([Stacks, Tag 08FE]), so `S` may be taken affine. Then `(f, ℱ)` is the base change of a proper
family `(f₀, ℱ₀)` of finite presentation, flat over a Noetherian `T`
(`AlgebraicGeometry.ProperFlatPerfection.exists_noetherianModel`); `R(f₀)_*ℱ₀` is perfect
(`AlgebraicGeometry.isPerfect_derivedPushforwardModules_single_of_isNoetherian`); its formation
commutes with the base change `S ⟶ T` (the base-change half of [Stacks, Tag 0B91] (2),
`AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.baseChangeDerivedPushforward`); and the
derived pullback of a perfect object is perfect ([Stacks, Tag 09UA]).

## Main results

All in the namespace `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic`.

* `perfectDerivedPushforward_of_baseChange`: the perfection half of [Stacks, Tag 0B91] (2) from
  its base-change half.

## Implementation notes

The two reductions are `isPerfect_derivedPushforward_singleFunctor_of_isAffine_of_baseChange` and
`isPerfect_derivedPushforward_singleFunctor_of_baseChange` in
`Scheme/DerivedCategoriesOfSchemes/ProperFlatModuleDirectImage.lean`, stated there without
the abbreviation `derivedPushforwardModule`; this file restates them with it.

The reduction takes the base-change half `BaseChangeDerivedPushforward` as an explicit argument;
the unconditional statement supplies it with `baseChangeDerivedPushforward`.

## References

* [Stacks Project, Tag 0B91](https://stacks.math.columbia.edu/tag/0B91)
* [Stacks Project, Tag 0A1H](https://stacks.math.columbia.edu/tag/0A1H)
* [Stacks Project, Tag 08CR](https://stacks.math.columbia.edu/tag/08CR)
* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
* [Stacks Project, Tag 09UA](https://stacks.math.columbia.edu/tag/09UA)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
attribute [local instance] SheafOfModules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward)

universe u

namespace AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

attribute [local instance 10000] HasDerivedCategory.standard

/-- `BaseChangeDerivedPushforward` implies `PerfectDerivedPushforward`. -/
theorem perfectDerivedPushforward_of_baseChange (hbc : BaseChangeDerivedPushforward.{u}) :
    PerfectDerivedPushforward.{u} := by
  intro X S f hfp hprop F hFfp hFflat
  exact isPerfect_derivedPushforward_singleFunctor_of_baseChange hbc f hfp hprop F hFfp hFflat

end AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
