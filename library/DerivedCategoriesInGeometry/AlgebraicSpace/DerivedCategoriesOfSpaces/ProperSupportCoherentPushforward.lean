/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ProperSupportCoherentPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.CoherentDerivedComparison
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSchemeTheoreticSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteDirectImageCoherence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Perfect.ProperModuleSupport

/-!
# The inputs of Stacks 08GC as properties of the target and of the morphism

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` which is locally of finite
type, with `Y` locally Noetherian, and let `𝓕` be a coherent `𝒪_X`-module whose support is
proper over `Y`.  **Stacks 08GC** asserts that `R^p f_*𝓕` is a coherent `𝒪_Y`-module for every
`p ≥ 0`.  The source's proof writes `𝓕 = i_*𝓖` for a closed subspace `i : Z → X` proper over `Y`
(Stacks 0CZI), uses that the higher direct images along `i` vanish (Stacks 07UH), the
degeneration of the relative Leray spectral sequence (Stacks 0734) and Stacks 08AR.  This file
names the last two inputs as properties, so that the reduction can be stated against them.

Stacks 08GC itself is
`AlgebraicGeometry.Space.isCoherent_higherDirectImage_of_hasProperSupport`; both properties below
are proved: `AlgebraicGeometry.Space.coherentHigherDirectImageOfProper_of_isLocallyNoetherian`
(Stacks 08AR over a locally Noetherian target) and
`AlgebraicGeometry.Space.higherDirectImageCompOfAcyclic` (Stacks 0734).

The higher direct images are `CategoryTheory.Functor.rightDerived` of
`AlgebraicGeometry.Space.modulePushforward`, at the module universe `u` of the structure rings
where that functor lives; injective resolutions are available there by
`AlgebraicGeometry.Space.hasInjectiveResolutions_modules`.

## Main definitions

* `AlgebraicGeometry.Space.CoherentHigherDirectImageOfProper`: **Stacks 08AR** for a fixed
  target, as a property of that target: the higher direct images of a coherent module along a
  proper morphism to it are coherent.
* `AlgebraicGeometry.Space.HigherDirectImageCompOfAcyclic`: the degeneration of the relative
  Leray spectral sequence of **Stacks 0734** that the source uses, as a property of `f`: for a
  closed immersion `i` into `X` whose higher direct images of `𝓖` vanish in positive degrees,
  `R^p f_*(i_*𝓖) ≅ R^p (i ≫ f)_*𝓖` for every `p`.

## References

* [Stacks Project, Lemma 75.7.10 (Tag 08GC)](https://stacks.math.columbia.edu/tag/08GC)
* [Stacks Project, Lemma 75.7.7 (Tag 0CZI)](https://stacks.math.columbia.edu/tag/0CZI)
* [Stacks Project, Lemma 69.20.2 (Tag 08AR)](https://stacks.math.columbia.edu/tag/08AR)
* [Stacks Project, Lemma 69.12.9 (Tag 07UH)](https://stacks.math.columbia.edu/tag/07UH)
* [Stacks Project, Lemma 21.14.7 (Tag 0734)](https://stacks.math.columbia.edu/tag/0734)
* [Stacks Project, Tag 07UG](https://stacks.math.columbia.edu/tag/07UG)
* [Stacks Project, Tag 07UB](https://stacks.math.columbia.edu/tag/07UB)
* [Stacks Project, Tag 04ZK](https://stacks.math.columbia.edu/tag/04ZK)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The two inputs -/

/-- **Stacks 08AR as a property of the target.**  An algebraic space `Y` over `S` has coherent
higher direct images from proper morphisms when for every proper `g : Z ⟶ Y` and every coherent
`𝒪_Z`-module `𝓖` the module `R^p g_*𝓖` is coherent, in every degree `p`.

Stacks 08AR says that every locally Noetherian `Y` has this property; that is
`AlgebraicGeometry.Space.coherentHigherDirectImageOfProper_of_isLocallyNoetherian`. -/
def CoherentHigherDirectImageOfProper (Y : AlgebraicSpaces B S hS) : Prop :=
  ∀ (Z : AlgebraicSpaces B S hS) (g : Z ⟶ Y), IsProper B S hS g.hom →
    ∀ G : Modules.{u, u} B S hS Z.1 Z.2, IsCoherent B S hS Z.1 Z.2 G → ∀ p : ℕ,
      have := hasInjectiveResolutions_modules B S hS Z.1 Z.2
      IsCoherent B S hS Y.1 Y.2 (((modulePushforward B S hS g).rightDerived p).obj G)

/-- **The degeneration of the relative Leray spectral sequence of Stacks 0734 that Stacks 08GC
uses, as a property of `f : X ⟶ Y`.**  For every closed immersion `i : Z ⟶ X` and every
`𝒪_Z`-module `𝓖` whose higher direct images along `i` vanish in positive degrees, the
identification

`R^p f_*(i_*𝓖) ≅ R^p (i ≫ f)_*𝓖`

holds in every degree `p`.

This is what the source draws from Stacks 0734: with `R^q i_*𝓖 = 0` for `q > 0` the second page
`R^p f_*(R^q i_*𝓖)` of the spectral sequence is concentrated in the row `q = 0`, so the spectral
sequence degenerates onto its abutment `R^{p+q} (i ≫ f)_*𝓖`.  Every morphism has this property:
`AlgebraicGeometry.Space.higherDirectImageCompOfAcyclic`. -/
def HigherDirectImageCompOfAcyclic {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) : Prop :=
  ∀ (Z : AlgebraicSpaces B S hS) (i : Z ⟶ X), IsClosedImmersion B S hS i.hom →
    ∀ G : Modules.{u, u} B S hS Z.1 Z.2,
    (∀ q : ℕ, 0 < q →
      have := hasInjectiveResolutions_modules B S hS Z.1 Z.2
      IsZero (((modulePushforward B S hS i).rightDerived q).obj G)) →
    ∀ p : ℕ,
      have := hasInjectiveResolutions_modules B S hS X.1 X.2
      have := hasInjectiveResolutions_modules B S hS Z.1 Z.2
      Nonempty (((modulePushforward B S hS f).rightDerived p).obj
          ((modulePushforward B S hS i).obj G) ≅
        ((modulePushforward B S hS (i ≫ f)).rightDerived p).obj G)

end AlgebraicGeometry.Space

end
