/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/TransportAlongIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffineTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback

/-!
# Transport of pseudo-coherence and of finite Tor dimension along a morphism of schemes

Two hypotheses of the affine case of Stacks 0DI7 are conditions on the module-level avatars of
objects of `D(𝒪_{V₀})` over an affine open `V₀`: pseudo-coherence, and finite Tor dimension over
the ring of sections of an affine open of the base. Both are obtained from the corresponding
condition upstairs by transporting it along `AlgebraicGeometry.IsAffineOpen.isoSpec` and reading
the result through Stacks 08E7, resp. Stacks 0DHY.

The pseudo-coherence half needs no hypothesis on the morphism at all: Stacks 09U7 is already the
statement for an arbitrary morphism of ringed spaces, and what is recorded here is its unbounded
form together with both forms in the spelling of a morphism of schemes. An isomorphism, and more
generally an open immersion, is a special case.

## Main results

* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPseudoCoherent_derivedPullback`: the
  derived pullback of a pseudo-coherent object along a morphism of ringed spaces is
  pseudo-coherent.
* `AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_derivedPullback` and
  `AlgebraicGeometry.Scheme.Hom.isPseudoCoherent_derivedPullback`: the same for a morphism of
  schemes, `m`-bounded and unbounded.

## Implementation notes

The unbounded pseudo-coherence predicate asks for a *single* complex which is
`m`-pseudo-coherent for every `m`, so it is not the conjunction over `m` of the bounded one; it
is nevertheless equivalent to that conjunction, by
`AlgebraicGeometry.RingedSpace.isPseudoCoherent_iff_forall`, which is what reduces the unbounded
statement to Stacks 09U7.

The Tor-dimension half is a composite of existing results, the only work being the passage between
the two descriptions of derived sheafification and of restriction of scalars: the hypothesis and
the conclusion are phrased at `CategoryTheory.Functor.mapDerivedCategory`, whereas Stacks 0DHY
is available at `CategoryTheory.Functor.mapHomologicalComplex` followed by the localisation
functor, and `CategoryTheory.Functor.mapDerivedCategoryFactors` crosses between them at the
canonical complex representing `𝕃`.

Which ring the module-level avatar lives over is decided by which identification of `V` with a
spectrum is used, and both are available without any comparison of the two:
`AlgebraicGeometry.IsAffineOpen.isoSpec` is `AlgebraicGeometry.Scheme.isoSpec` followed by
`AlgebraicGeometry.Scheme.Opens.topIso`, so the first lands on `Spec Γ(X, V)` and the second on
`Spec Γ(V.toScheme, ⊤)`, and Stacks 0DHY is available at each — at `f.appLE U V e` by
`AlgebraicGeometry.exists_hasTorAmplitudeOver_resLE_iff` and at `(f.resLE U V e).appTop` by
`AlgebraicGeometry.exists_hasTorAmplitudeOver_specMap_appTop_iff`. Each statement below is
therefore proved from the existing result at its own spelling; no transport of finite Tor dimension
along `AlgebraicGeometry.Scheme.Opens.topIso` is needed, and none is carried out.

Everything is stated at `CategoryTheory.HasDerivedCategory.standard`, the model in which the
derived pullback and its coherences are built. The local instance is given a high priority
because part of the import closure supplies a global instance of the same class.

## References

* [Stacks Project, Definition 20.46.4 (Tag 08CB)](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks Project, Lemma 20.46.9 (Tag 08CC)](https://stacks.math.columbia.edu/tag/08CC)
* [Stacks Project, Lemma 20.46.13 (Tag 09U7)](https://stacks.math.columbia.edu/tag/09U7)
* [Stacks Project, Lemma 36.10.2 (Tag 08E7)](https://stacks.math.columbia.edu/tag/08E7)
* [Stacks Project, Lemma 35.9.1 (Tag 0DI7)](https://stacks.math.columbia.edu/tag/0DI7)
* [Stacks Project, Lemma 36.21.3 (Tag 0DHY)](https://stacks.math.columbia.edu/tag/0DHY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open RingedSpaceModuleAdjunction
open DCAG.TorAmplitude
open AlgebraicGeometry.BaseChangeTorAmplitude
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

/-- **The derived pullback of a pseudo-coherent object along a morphism of ringed spaces is
pseudo-coherent.** The unbounded form of Stacks 09U7. -/
public theorem isPseudoCoherent_derivedPullback {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (E : DerivedCategory (OXMod.{u, u} Y)) (hE : IsPseudoCoherent (X := Y) E) :
    IsPseudoCoherent (X := X) ((derivedPullback f).obj E) :=
  (isPseudoCoherent_iff_forall ((derivedPullback f).obj E)).2 fun m =>
    isPseudoCoherentFrom_derivedPullback f E m ((isPseudoCoherent_iff_forall E).1 hE m)

end AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

namespace AlgebraicGeometry.Scheme.Hom

/-- **The derived pullback of an `m`-pseudo-coherent object along a morphism of schemes is
`m`-pseudo-coherent.** Stacks 09U7 read at the morphism of ringed spaces underlying `f`. -/
public theorem isPseudoCoherentFrom_derivedPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : DerivedCategory (OXMod.{u, u} Y.toRingedSpace)) (m : ℤ)
    (hE : RingedSpace.IsPseudoCoherentFrom (X := Y.toRingedSpace) E m) :
    RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace)
      ((derivedPullback f.toLRSHom.toShHom).obj E) m :=
  RingedSpace.KFlatDerivedPullback.isPseudoCoherentFrom_derivedPullback f.toLRSHom.toShHom E m hE

/-- **The derived pullback of a pseudo-coherent object along a morphism of schemes is
pseudo-coherent.** The unbounded form of
`AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_derivedPullback`. -/
public theorem isPseudoCoherent_derivedPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : DerivedCategory (OXMod.{u, u} Y.toRingedSpace))
    (hE : RingedSpace.IsPseudoCoherent (X := Y.toRingedSpace) E) :
    RingedSpace.IsPseudoCoherent (X := X.toRingedSpace)
      ((derivedPullback f.toLRSHom.toShHom).obj E) :=
  RingedSpace.KFlatDerivedPullback.isPseudoCoherent_derivedPullback f.toLRSHom.toShHom E hE

end AlgebraicGeometry.Scheme.Hom

end
