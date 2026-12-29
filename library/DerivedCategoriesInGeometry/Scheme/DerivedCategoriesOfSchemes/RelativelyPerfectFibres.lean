/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBoundedBelow
public import Preliminaries.MoreOnAlgebra.Tor.Presentation
public import Mathlib.AlgebraicGeometry.ResidueField
import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineEssentialSurjectivity
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.BaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Tensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedBelowCompact
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.HomSystem
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Criterion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBaseChangeTorAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectOpenLocality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBaseOpen

/-!
# Derived fibres of an object of finite Tor dimension over the base, and Stacks 0GEH

Let `f : X ⟶ S` be a morphism of schemes and let `E` be an object of `D(𝒪_X)` of Tor amplitude
in `[a, b]` over `S`, in the stalkwise sense of Stacks 0C0V. Then the cohomology of `E` is
concentrated in `[a, b]`, and so is the cohomology of the derived pullback of `E` along any base
change of `f`. Taking the base change to be `Spec κ(s) ⟶ S` gives the derived fibre
`L(X_s ⟶ X)^*E`, which is therefore bounded below, hence locally bounded below: this is the
second clause of condition (2) of Stacks 0GEH.

Flatness of `f` is what makes the fibre square Tor independent, so that Tor amplitude over the
base transports across it by Stacks 0C0V; the argument needs nothing else of the fibre.

The fibrewise criterion, Stacks 0GEH, follows: let `f : X ⟶ S` be flat and locally of finite
presentation and let `E` be a pseudo-coherent object of `D(𝒪_X)`. Then `E` is `S`-perfect if and
only if `E` is locally bounded below and for every point `s` of `S` the derived fibre
`L(X_s ⟶ X)^*E` of `D(𝒪_{X_s})` is locally bounded below.

## Main results

* `AlgebraicGeometry.torIndependent_of_flat`: a flat morphism is Tor independent from every
  other morphism to the same base.

## Implementation notes

Tor amplitude over the base is read on the stalk complexes of a representing complex, viewed
over the local rings of `S`; at a point `x` it is the canonical Tor amplitude of
`AlgebraicGeometry.relativeStalkComplex`. Canonical Tor amplitude in `[a, b]` bounds the
cohomology of a complex of modules to `[a, b]`, since Stacks 0654 produces a flat representative
concentrated there; and the stalk functor and restriction of scalars along the germ map of `f`
are both exact and both reflect zero objects, so that bound propagates to the cohomology sheaves
of `E`.

The hypothesis `HasTorAmplitudeOver` is the stalkwise Tor amplitude of Stacks 0C0V in one global
interval. On an affine scheme it is identified with the Tor clause of relative perfectness,
Stacks 0DI0, by
`AffinePerfectDescent.exists_hasTorAmplitudeOver_of_locallyHasFiniteTorDimension`; this gives the
implication (1) ⇒ (2) of Stacks 0GEH on affine schemes. The converse on affine schemes is
`AffinePerfectDescent.isPerfectRelativeTo_of_isLocallyBoundedBelow_and_fibres` (Stacks 0GHJ
through the tilde dictionary).

The general case follows the source: everything is local, so one reduces to affine opens
`U ⊆ X` and `V ⊆ S` with `f(U) ⊆ V`. Relative perfectness restricts to and glues from such `U`
(`AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_of_forall_mem`) and does not see the passage
from `S` to `V` (`AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_baseOpen_iff`). The fibre of
`U ⟶ V` over `s ∈ V` is an open subscheme of the fibre of `f` over the image of `s` in `S`, and
these opens cover the fibres of `f`. On an affine scheme a pseudo-coherent object has
quasi-coherent cohomology (Stacks 08E5), hence is the derived sheafification of a complex of
modules, and the affine case is transported along `AlgebraicGeometry.Scheme.isoSpec`.

## References

* [Stacks Project, Lemma 36.35.13 (Tag 0GEH)](https://stacks.math.columbia.edu/tag/0GEH)
* [Stacks Project, Lemma 36.19.3 (Tag 0C0V)](https://stacks.math.columbia.edu/tag/0C0V)
* [Stacks Project, Definition 36.35.1 (Tag 0DI0)](https://stacks.math.columbia.edu/tag/0DI0)
* [Stacks Project, Lemma 15.66.4 (Tag 0654)](https://stacks.math.columbia.edu/tag/0654)
* [Stacks Project, Lemma 15.85.10 (Tag 0GHJ)](https://stacks.math.columbia.edu/tag/0GHJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open DCAG.TorAmplitude

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard SheafOfModules.instAbelian

/-! ### Tor independence from a flat morphism -/

/-- **A flat morphism is Tor independent from every morphism to the same base.** At a pair of
points over a common point of `S` the local ring of `X` is flat over the local ring of `S`, and
the higher Tor modules of a flat module vanish. -/
public theorem torIndependent_of_flat {X S Y : Scheme.{u}} (f : X ⟶ S) [Flat f] (g : Y ⟶ S) :
    TorIndependent f g := by
  intro x y h p hp
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  let _ : Algebra (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
    AlgebraicGeometry.Flat.stalkMap f x
  exact isZero_Tor_succ_of_flat _ _ n

end AlgebraicGeometry

/-! ### Stacks 0GEH -/

open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

end
