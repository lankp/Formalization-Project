/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatFibreEulerCharacteristic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreEulerCharacteristic
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatModuleDirectImage
import Preliminaries.Tags.StacksAttribute

/-!
# The Euler characteristic of the fibres of a proper flat family

Let `f : X ⟶ S` be a proper morphism of finite presentation and let `ℱ` be an `𝒪_X`-module of
finite presentation, flat over `S`. [Stacks, Tag 0B9T] asserts that

* the function `s ↦ χ(X_s, ℱ_s)` is locally constant on `S`, and
* formation of that function commutes with base change.

The source proof is a reduction: by cohomology and base change ([Stacks, Tag 0B91]) the object
`K = Rf_*ℱ` of `D(𝒪_S)` is perfect and its formation commutes with arbitrary base change, so the
function in question is `s ↦ ∑ (-1)^i dim_{κ(s)} H^i(K ⊗^L_{𝒪_S} κ(s))`, and that function is
locally constant by [Stacks, Tag 0BDJ].

This file is that reduction, with nothing granted. [Stacks, Tag 0BDJ] is
`AlgebraicGeometry.DerivedFibreBetti.isLocallyConstant_chiDerivedFibre`, and the base-change
property of the derived-fibre Euler characteristic is
`AlgebraicGeometry.DerivedFibreBetti.chiDerivedFibre_derivedPullback`. The two halves of
[Stacks, Tag 0B91] (2) used are proved in
`Scheme/DerivedCategoriesOfSchemes/ProperFlatModuleDirectImage.lean`, which this file
imports: perfection of `Rf_*ℱ` is `isPerfect_derivedPushforward_singleFunctor_of_isProper`, and the
base-change isomorphism `Lg^*Rf_*ℱ ≅ Rf'_*(g')^*ℱ` is
`nonempty_derivedPullback_derivedPushforward_singleFunctor_iso`, both in the namespace
`AlgebraicGeometry.ProperFlatFibreEulerCharacteristic`.

## Main definitions

* `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.derivedPushforwardModule`: the object
  `Rf_*ℱ` of `D(𝒪_S)`, for an `𝒪_X`-module `ℱ` placed in degree zero.
* `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.PerfectDerivedPushforward`: the statement
  of the perfection half of [Stacks, Tag 0B91], clause (2), as a proposition; it is proved as
  `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.perfectDerivedPushforward`.
* `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.BaseChangeDerivedPushforward`: the
  statement of the base-change half of [Stacks, Tag 0B91], clause (2), in the untensored form the
  source uses it, as a proposition; it is proved as
  `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.baseChangeDerivedPushforward`.

## Main results

* `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.isLocallyConstant_chiFibre`: **the first
  conclusion of [Stacks, Tag 0B9T]**, that function is locally constant on `S`.

## Implementation notes

**In what form the function is taken.** The function below is the derived-fibre Euler
characteristic of `Rf_*ℱ`, `AlgebraicGeometry.DerivedFibreBetti.chiDerivedFibre`, which is the
form the source's own proof works with after its first sentence. The identification with
`s ↦ χ(X_s, ℱ_s)`, which the source gets by applying the base-change half of
[Stacks, Tag 0B91] to `Spec κ(s) ⟶ S`, is made downstream of this file, in
`Scheme/DerivedCategoriesOfSchemes/ProperFlatFibreEulerCharacteristicUnconditional.lean`, as
`AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.fibreEulerCharacteristic_eq_chiDerivedFibre`;
the two conclusions of [Stacks, Tag 0B9T] for `s ↦ χ(X_s, ℱ_s)` itself are
`AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.isLocallyConstant_fibreEulerCharacteristic`
and `AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.fibreEulerCharacteristic_baseChange`
there.

**The inputs from [Stacks, Tag 0B91].** Both are proved, in
`Scheme/DerivedCategoriesOfSchemes/ProperFlatModuleDirectImage.lean`. Perfection of `Rf_*ℱ`
is the support form of [Stacks, Tag 0A1H] for a module at the closed subset `X`, which is proper
over `S`; the base-change isomorphism comes from [Stacks, Tag 0DJ9] and the stalk check of
[Stacks, Tag 0DJ8]. They are stated there in terms of `derivedPushforward` and
`DerivedCategory.singleFunctor` rather than with `derivedPushforwardModule`, because that module
sits below this one in the import graph; the propositions `PerfectDerivedPushforward` and
`BaseChangeDerivedPushforward` of this file are proved further downstream, as
`perfectDerivedPushforward` and `baseChangeDerivedPushforward`.

**What is proved.** Local constancy is [Stacks, Tag 0BDJ] at the perfect object `Rf_*ℱ`.
Commutation with base change is the base-change isomorphism combined with
`AlgebraicGeometry.DerivedFibreBetti.chiDerivedFibre_derivedPullback` — the base-change clause of
[Stacks, Tag 0BDI], summed over the degrees — and with the invariance of the derived-fibre Euler
characteristic under isomorphism. The function `chiFibre` takes a proof of pseudo-coherence of the
object as an argument, which is what `chiDerivedFibre` needs; the base-change statement holds for
every such proof `hpc`, `hpc'` on the two sides (they exist, by perfection of `Rf_*ℱ` and of
`Rf'_*(g')^*ℱ`, and the value of the function does not depend on them).

## References

* [Stacks Project, Tag 0B9T](https://stacks.math.columbia.edu/tag/0B9T)
* [Stacks Project, Tag 0B91](https://stacks.math.columbia.edu/tag/0B91)
* [Stacks Project, Tag 0BDJ](https://stacks.math.columbia.edu/tag/0BDJ)
* [Stacks Project, Tag 0BDI](https://stacks.math.columbia.edu/tag/0BDI)
* [Stacks Project, Tag 0A1H](https://stacks.math.columbia.edu/tag/0A1H)
* [Stacks Project, Tag 0DJ8](https://stacks.math.columbia.edu/tag/0DJ8)
* [Stacks Project, Tag 0DJ9](https://stacks.math.columbia.edu/tag/0DJ9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward)

universe u

namespace AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

attribute [local instance] HasDerivedCategory.standard

/-! ### The derived pushforward of a module -/

/-- **The object `Rf_*ℱ` of `D(𝒪_S)`**, for an `𝒪_X`-module `ℱ`: the derived pushforward along
`f` of `ℱ` placed in degree zero. This is the object `K` of the proof of [Stacks, Tag 0B9T]. -/
public abbrev derivedPushforwardModule {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) :
    DerivedCategory S.Modules :=
  (derivedPushforward f.toLRSHom.toShHom).obj
    ((DerivedCategory.singleFunctor X.Modules 0).obj F)

/-! ### The two clauses of Stacks 0B91 used, as propositions -/

/-- **The perfection half of [Stacks, Tag 0B91], clause (2)**, as a proposition: for every
proper morphism `f : X ⟶ S` of finite presentation and every `𝒪_X`-module `ℱ` of finite
presentation, flat over `S`, the object `Rf_*ℱ` of `D(𝒪_S)` is perfect.

It is proved as `perfectDerivedPushforward`, and, written out, as
`isPerfect_derivedPushforward_singleFunctor_of_isProper`. -/
public def PerfectDerivedPushforward : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), FinitePresentation f → IsProper f →
    ∀ F : X.Modules, F.IsFinitePresentation → IsFlatOver f.toLRSHom.toShHom F →
      RingedSpace.IsPerfect.{u, u + 1} (X := S.toRingedSpace) (derivedPushforwardModule f F)

/-- **The base-change half of [Stacks, Tag 0B91], clause (2)**, as a proposition, in the
untensored form the source's proof uses it: for every cartesian square

```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```

with `f` proper of finite presentation and every `𝒪_X`-module `ℱ` of finite presentation, flat
over `S`, there is an isomorphism `Lg^*Rf_*ℱ ≅ Rf'_*(g')^*ℱ` in `D(𝒪_{S'})` — note the ordinary
pullback of `ℱ`, as the source's boldface demands.

It is proved as `baseChangeDerivedPushforward`, and, written out, follows from
`nonempty_derivedPullback_derivedPushforward_singleFunctor_iso`. -/
public def BaseChangeDerivedPushforward : Prop :=
  ∀ {X S X' S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (f' : X' ⟶ S') (g' : X' ⟶ X),
    IsPullback g' f' f g → FinitePresentation f → IsProper f →
    ∀ F : X.Modules, F.IsFinitePresentation → IsFlatOver f.toLRSHom.toShHom F →
      Nonempty ((derivedPullback g.toLRSHom.toShHom).obj (derivedPushforwardModule f F) ≅
        derivedPushforwardModule f' ((Scheme.Modules.pullback g').obj F))

end AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

end
