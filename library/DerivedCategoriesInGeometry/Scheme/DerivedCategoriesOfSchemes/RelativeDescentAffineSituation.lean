/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentAffineSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineEssentialSurjectivity
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionBaseTransport
public import Preliminaries.CohomologyOfSheaves.TransportAlongIso
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Relative perfectness across an isomorphism of a morphism of schemes

Relative perfectness of Stacks 0DI0 is a condition on a morphism `f : X ⟶ S` and an object of
`D(𝒪_X)`. Its second clause reads finite Tor dimension on the inverse-image ringed space
`(X, f^{-1}𝒪_S)`, so it is not visibly invariant under replacing `f` by an isomorphic morphism.
This file compares the inverse-image ringed spaces over two isomorphic bases, and transports
relative perfectness along an isomorphism of morphisms of schemes, granted a matching of derived
restriction of scalars with derived pullback.

The comparison is the isomorphism of ringed spaces
`(Z, i^{-1}𝒪_S) ≅ (Z', i'^{-1}𝒪_{S'})` attached to an isomorphism `β : S ≅ S'` of ringed spaces
and a homeomorphism `h : Z ≅ Z'` over it. At `β = S.isoSpec`, `h = X.isoSpec` and `i = f.base` it
is the isomorphism `(X, f^{-1}𝒪_S) ≅ (Spec Γ(X), (Spec f^{♯})^{-1}𝒪_{Spec Γ(S)})`. Its
construction needs nothing about schemes: pullback of sheaves along the inverse of a
homeomorphism is pushforward along it, the structure sheaf of `S` is the pullback of that of `S'`
because the structure-sheaf datum of an isomorphism of ringed spaces is itself an isomorphism,
and the composition coherence of Stacks 008I splices the two.

The identification of `(derivedScalarRestriction f).obj (Lα^*E)` with the derived pullback along
that isomorphism of `(derivedScalarRestriction f').obj E` is a hypothesis of
`AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_derivedPullback_iso_iff`. Given it, the
pseudo-coherence clause transports with no hypothesis at all, and the Tor-dimension clause
transports by
`AlgebraicGeometry.RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_iso_iff`.

## Main definitions

* `AlgebraicGeometry.Scheme.forgetToRingedSpace`: a scheme, and a morphism of schemes, read as a
  ringed space and a morphism of ringed spaces.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherent_derivedPullback_iso_iff`: pseudo-coherence
  transports along an isomorphism of ringed spaces, in both directions and with no hypothesis.
* `AlgebraicGeometry.RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_of_iso`: at
  the canonical certificate family, locally finite Tor dimension depends only on the isomorphism
  class of the object.
* `AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_derivedPullback_iso_iff`: relative
  perfectness of Stacks 0DI0 transports along an isomorphism of a morphism of schemes, granted
  the matching of derived restriction of scalars with derived pullback.

## Implementation notes

**The affineness hypothesis carried.** Quasi-compactness of the source, as
`CompactSpace X.carrier`, in `isPerfectRelativeTo_derivedPullback_iso_iff`, and affineness of
both schemes in `isPerfectRelativeTo_isoSpec_iff`, where it is what makes
`AlgebraicGeometry.Scheme.isoSpec` exist. Quasi-compactness is inherited by the inverse-image
ringed space, whose space is unchanged, through
`AlgebraicGeometry.RingedSpace.compactSpace_inverseImage`, and it is what
`AlgebraicGeometry.RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_iso_iff` asks
for: the local condition quantifies over an open covering. The comparisons of this file need
neither hypothesis; `inverseImageIsoOfBaseIso` is stated for arbitrary ringed spaces and an
arbitrary continuous map.

**Universes and the derived-category model.** Everything is at
`CategoryTheory.HasDerivedCategory.standard`, installed with priority `10000` as the import
closure requires, and at `AlgebraicGeometry.RingedSpace.{u, u}`, the only universe pattern at
which `DCAG.Cohomology.TorAmplitude.HasTorAmplitude` and the two spellings of the category of
`𝒪_X`-modules can both be stated.

## References

* [Stacks Project, Definition 36.35.1 (Tag 0DI0)](https://stacks.math.columbia.edu/tag/0DI0)
* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
* [Stacks Project, Lemma 36.35.6 (Tag 0DI8)](https://stacks.math.columbia.edu/tag/0DI8)
* [Stacks Project, Lemma 36.10.4 (Tag 0DHY)](https://stacks.math.columbia.edu/tag/0DHY)
* [Stacks Project, Definition 20.48.1 (Tag 08CG)](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Lemma 20.46.13 (Tag 09U7)](https://stacks.math.columbia.edu/tag/09U7)
* [Stacks Project, Lemma 20.57.5 (Tag 09U8)](https://stacks.math.columbia.edu/tag/09U8)
* [Stacks Project, Tag 008I](https://stacks.math.columbia.edu/tag/008I)
* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
* [Stacks Project, Tag 08DG](https://stacks.math.columbia.edu/tag/08DG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.Scheme

/-- A scheme read as a ringed space, and a morphism of schemes as a morphism of ringed spaces.
This is the composite of the two forgetful functors, and it agrees on objects with
`AlgebraicGeometry.Scheme.toRingedSpace` and on morphisms with `f.toLRSHom.toShHom`, both by
`rfl`; it is introduced only so that an isomorphism of schemes can be carried to an isomorphism
of ringed spaces. -/
abbrev forgetToRingedSpace : Scheme.{u} ⥤ RingedSpace.{u, u} :=
  Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.RingedSpace

/-! ### The two clauses of Stacks 0DI0 across an isomorphism -/

/-- **Pseudo-coherence transports along an isomorphism of ringed spaces**, in both directions and
with no hypothesis on the spaces. One direction is the unbounded form of Stacks 09U7 at `e`; the
other is that form at `e⁻¹` followed by cancelling the two derived pullbacks with
`DCAG.Cohomology.TorAmplitude.derivedPullbackHomCompInvIso`, pseudo-coherence being invariant
under isomorphism in the derived category. -/
theorem isPseudoCoherent_derivedPullback_iso_iff {X Y : RingedSpace.{u, u}} (e : X ≅ Y)
    (E : DerivedCategory (OXMod.{u, u} Y)) :
    IsPseudoCoherent (X := X) ((derivedPullback e.hom).obj E) ↔ IsPseudoCoherent (X := Y) E := by
  refine ⟨fun h => ?_, fun h =>
    KFlatDerivedPullback.isPseudoCoherent_derivedPullback e.hom E h⟩
  exact (KFlatDerivedPullback.isPseudoCoherent_derivedPullback e.inv _ h).of_iso
    ((DCAG.Cohomology.TorAmplitude.derivedPullbackHomCompInvIso e).app E)

/-- **At the canonical certificate family, locally finite Tor dimension depends only on the
isomorphism class of the object.** The same open covering serves, restriction to an open subspace
is a functor, and Tor amplitude on each member is invariant under isomorphism. -/
theorem locallyHasFiniteTorDimension_canonicalCertificate_of_iso {Y : RingedSpace.{u, u}}
    {E E' : DerivedCategory (OXMod.{u, u} Y)} (e : E ≅ E')
    (h : LocallyHasFiniteTorDimension Y (canonicalCertifiedDerivedSheafTensoringFamily Y) E) :
    LocallyHasFiniteTorDimension Y (canonicalCertifiedDerivedSheafTensoringFamily Y) E' := by
  rw [locallyHasFiniteTorDimension_canonicalCertificate_iff] at h ⊢
  obtain ⟨J, U, hU, hfin⟩ := h
  refine ⟨J, U, hU, fun i => ?_⟩
  obtain ⟨a, b, hab⟩ := hfin i
  exact ⟨a, b, DCAG.Cohomology.TorAmplitude.FlatOpcycles.hasTorAmplitude_of_iso hab
    ((PseudoCoherence.restrictModules Y (U i)).mapDerivedCategory.mapIso e).symm⟩

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.Scheme.Hom

/-- **Relative perfectness of Stacks 0DI0 transports along an isomorphism of a morphism of
schemes**, granted the matching of derived restriction of scalars with derived pullback.

Let `f : X ⟶ S` and `f' : X' ⟶ S'` be flat and locally of finite presentation, with `X`
quasi-compact, let `α : X ≅ X'` be an isomorphism of the underlying ringed spaces and
`e : (X, f^{-1}𝒪_S) ≅ (X', f'^{-1}𝒪_{S'})` an isomorphism of the inverse-image ringed spaces, and
let `E` be an object of `D(𝒪_{X'})`. If derived restriction of scalars along `f` of `Lα^*E` is the
derived pullback along `e` of derived restriction of scalars along `f'` of `E`, then `Lα^*E` is
`S`-perfect exactly when `E` is `S'`-perfect, relative perfectness being read at the canonical
certificate family on both sides.

The pseudo-coherence clause is
`AlgebraicGeometry.RingedSpace.isPseudoCoherent_derivedPullback_iso_iff` and needs neither the
hypothesis nor the quasi-compactness; the Tor-dimension clause is
`AlgebraicGeometry.RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_iso_iff`, which
is where both enter. -/
theorem isPerfectRelativeTo_derivedPullback_iso_iff {X X' S S' : Scheme.{u}} (f : X ⟶ S)
    (f' : X' ⟶ S') [Flat f] [LocallyOfFinitePresentation f] [Flat f']
    [LocallyOfFinitePresentation f'] [CompactSpace X.carrier]
    (α : X.toRingedSpace ≅ X'.toRingedSpace)
    (e : RingedSpace.inverseImage S.toRingedSpace f.base ≅
      RingedSpace.inverseImage S'.toRingedSpace f'.base)
    (E : DerivedCategory (OXMod.{u, u} X'.toRingedSpace))
    (hmatch : (derivedScalarRestriction f).obj ((derivedPullback α.hom).obj E) ≅
      (derivedPullback e.hom).obj ((derivedScalarRestriction f').obj E)) :
    f.IsPerfectRelativeTo (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily _)
        ((derivedPullback α.hom).obj E) ↔
      f'.IsPerfectRelativeTo (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily _) E := by
  refine and_congr (RingedSpace.isPseudoCoherent_derivedPullback_iso_iff α E) ?_
  refine Iff.trans ⟨fun h =>
      RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_of_iso hmatch h,
    fun h => RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_of_iso hmatch.symm h⟩ ?_
  exact RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_iso_iff e _

end AlgebraicGeometry.Scheme.Hom

end
