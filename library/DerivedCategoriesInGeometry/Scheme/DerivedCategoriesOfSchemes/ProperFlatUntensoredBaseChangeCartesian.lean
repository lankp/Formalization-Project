/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatUntensoredBaseChangeCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatUntensoredBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatFibreEulerCharacteristic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StalkCohomologyMap
public import Preliminaries.Categories.Functor.IsIsoMapOfHypothesis
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.DerivedCategories.HomotopyCategory.Minus
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PointwiseBaseChangeIso
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.KFlatTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.FlatOverModel

/-!
# The base change of `Rf_*ℱ` for `f` proper and `ℱ` flat over the base, unconditionally

For a cartesian square

```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```

with `f` proper of finite presentation, and an `𝒪_X`-module `ℱ` of finite presentation and flat
over `S`, the base-change half of [Stacks, Tag 0B91] gives `Lg^*Rf_*ℱ ≅ Rf'_*(g')^*ℱ`.  This is
`AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.BaseChangeDerivedPushforward`, proved here
with nothing granted.

The proof does not pass through the tensor form at all: the stalk check of the proof of
[Stacks, Tag 0A1D] gives the pointwise condition of [Stacks, Tag 0DJ8] for the comparison
`L(g')^*ℱ ⟶ (g')^*ℱ`, and [Stacks, Tag 0DJ9] turns it into the invertibility of
`Lg^*Rf_*ℱ ⟶ Rf'_*(g')^*ℱ`.

## Main results

* `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.baseChangeDerivedPushforward`:
  `BaseChangeDerivedPushforward`.

## References

* [Stacks Project, Tag 0B91](https://stacks.math.columbia.edu/tag/0B91)
* [Stacks Project, Tag 0A1D](https://stacks.math.columbia.edu/tag/0A1D)
* [Stacks Project, Tag 0DJ9](https://stacks.math.columbia.edu/tag/0DJ9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward)
open DCAG.Cohomology.DerivedPullbackTensor (derivedPullbackNatTrans pullbackComplex)
open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor)
open AlgebraicGeometry.ProperFlatBaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

/-- **`Lg^*Rf_*ℱ ≅ Rf'_*(g')^*ℱ`** for a cartesian square with `f` quasi-compact and
quasi-separated and an `𝒪_X`-module `ℱ` flat over `S` such that `ℱ` and `(g')^*ℱ` are
quasi-coherent. -/
theorem nonempty_derivedPullback_derivedPushforwardModule_iso {X S X' S' : Scheme.{u}}
    {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X} (hsq : IsPullback g' f' f g)
    [QuasiCompact f] [QuasiSeparated f] (F : X.Modules) (hFq : F.IsQuasicoherent)
    (hF'q : ((Scheme.Modules.pullback g').obj F).IsQuasicoherent)
    (hFflat : IsFlatOver f.toLRSHom.toShHom F) :
    Nonempty ((derivedPullback g.toLRSHom.toShHom).obj (derivedPushforwardModule f F) ≅
      derivedPushforwardModule f' ((Scheme.Modules.pullback g').obj F)) :=
  nonempty_derivedPullback_derivedPushforward_singleFunctor_iso hsq F hFq hF'q hFflat

/-- **The base-change half of [Stacks, Tag 0B91], clause (2), in untensored form, holds**: for
every cartesian square with `f` proper of finite presentation and every `𝒪_X`-module `ℱ` of
finite presentation, flat over `S`, `Lg^*Rf_*ℱ ≅ Rf'_*(g')^*ℱ`. -/
theorem baseChangeDerivedPushforward : BaseChangeDerivedPushforward.{u} := by
  intro X S X' S' f g f' g' hsq hf hproper F hFfp hFflat
  have := hFfp
  exact nonempty_derivedPullback_derivedPushforwardModule_iso hsq F
    (isQuasicoherent_of_isFinitePresentation F)
    (isQuasicoherent_of_isFinitePresentation _) hFflat

end AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

end
