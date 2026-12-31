/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentAffineSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineEssentialSurjectivity
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffineTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectObject
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionBaseTransport
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules

/-!
# Relative perfectness across an isomorphism of a morphism of schemes

Relative perfectness ([Stacks, Tag 0DI0]) of an object of `D(𝒪_X)` for a morphism `f : X ⟶ S` has
two parts: pseudo-coherence, and finite Tor dimension on the ringed space `(X, f⁻¹𝒪_S)`. Both are
invariant under isomorphisms of ringed spaces and of objects.

## Main definitions

* `AlgebraicGeometry.Scheme.forgetToRingedSpace`: a scheme, and a morphism of schemes, read as a
  ringed space and a morphism of ringed spaces.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherent_derivedPullback_iso_iff`: pseudo-coherence
  transports along an isomorphism of ringed spaces, in both directions and with no hypothesis.
* `AlgebraicGeometry.RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_of_iso`: at
  the canonical certificate family, locally finite Tor dimension depends only on the isomorphism
  class of the object.
* `AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_derivedPullback_iso_iff`: invariance
  of relative perfectness under isomorphisms of `X` and of `(X, f⁻¹𝒪_S)`.

## References

* [Stacks, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
* [Stacks, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
* [Stacks, Tag 0DI8](https://stacks.math.columbia.edu/tag/0DI8)
* [Stacks, Tag 0DHY](https://stacks.math.columbia.edu/tag/0DHY)
* [Stacks, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks, Tag 09U7](https://stacks.math.columbia.edu/tag/09U7)
* [Stacks, Tag 09U8](https://stacks.math.columbia.edu/tag/09U8)
* [Stacks, Tag 008I](https://stacks.math.columbia.edu/tag/008I)
* [Stacks, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
* [Stacks, Tag 08DG](https://stacks.math.columbia.edu/tag/08DG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.Scheme

/-- The functor from schemes to ringed spaces. -/
abbrev forgetToRingedSpace : Scheme.{u} ⥤ RingedSpace.{u, u} :=
  Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.RingedSpace

/-! ### Pseudo-coherence and finite Tor dimension across an isomorphism -/

/-- Let `e : X ≅ Y` be an isomorphism of ringed spaces. An object of `D(𝒪_Y)` is pseudo-coherent if
and only if its derived pullback to `X` is. -/
theorem isPseudoCoherent_derivedPullback_iso_iff {X Y : RingedSpace.{u, u}} (e : X ≅ Y)
    (E : DerivedCategory (OXMod.{u, u} Y)) :
    IsPseudoCoherent (X := X) ((derivedPullback e.hom).obj E) ↔ IsPseudoCoherent (X := Y) E := by
  refine ⟨fun h ↦ ?_, fun h ↦
    KFlatDerivedPullback.isPseudoCoherent_derivedPullback e.hom E h⟩
  exact (KFlatDerivedPullback.isPseudoCoherent_derivedPullback e.inv _ h).of_iso
    ((DCAG.Cohomology.TorAmplitude.derivedPullbackHomCompInvIso e).app E)

/-- Locally finite Tor dimension depends only on the isomorphism class of the object. -/
theorem locallyHasFiniteTorDimension_canonicalCertificate_of_iso {Y : RingedSpace.{u, u}}
    {E E' : DerivedCategory (OXMod.{u, u} Y)} (e : E ≅ E')
    (h : LocallyHasFiniteTorDimension Y
      (canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} Y) E) :
    LocallyHasFiniteTorDimension Y
      (canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} Y) E' := by
  rw [locallyHasFiniteTorDimension_canonicalCertificate_iff.{u + 1, u + 1, u}] at h ⊢
  obtain ⟨J, U, hU, hfin⟩ := h
  refine ⟨J, U, hU, fun i ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hfin i
  exact ⟨a, b, DCAG.Cohomology.TorAmplitude.HasTorAmplitude.of_iso.{u, u + 1} hab
    ((restrictModules Y (U i)).mapDerivedCategory.mapIso e).symm⟩

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.Scheme.Hom

/-- Let `α : X ≅ X'` and `e : (X, f⁻¹𝒪_S) ≅ (X', f'⁻¹𝒪_{S'})` be isomorphisms of ringed spaces with
`X` quasi-compact, and `E` an object of `D(𝒪_{X'})` such that `Lα^*E`, considered over `f⁻¹𝒪_S`, is
isomorphic to `Le^*` of `E` considered over `f'⁻¹𝒪_{S'}`. Then `Lα^*E` is `S`-perfect if and only if
`E` is `S'`-perfect. -/
theorem isPerfectRelativeTo_derivedPullback_iso_iff {X X' S S' : Scheme.{u}} (f : X ⟶ S)
    (f' : X' ⟶ S') [Flat f] [LocallyOfFinitePresentation f] [Flat f']
    [LocallyOfFinitePresentation f'] [CompactSpace X.carrier]
    (α : X.toRingedSpace ≅ X'.toRingedSpace)
    (e : RingedSpace.inverseImage S.toRingedSpace f.base ≅
      RingedSpace.inverseImage S'.toRingedSpace f'.base)
    (E : DerivedCategory (OXMod.{u, u} X'.toRingedSpace))
    (hmatch : (derivedScalarRestriction f).obj ((derivedPullback α.hom).obj E) ≅
      (derivedPullback e.hom).obj ((derivedScalarRestriction f').obj E)) :
    f.IsPerfectRelativeTo (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
        ((derivedPullback α.hom).obj E) ↔
      f'.IsPerfectRelativeTo
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) E := by
  refine and_congr (RingedSpace.isPseudoCoherent_derivedPullback_iso_iff α E) ?_
  refine Iff.trans ⟨fun h ↦
      RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_of_iso hmatch h,
    fun h ↦ RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_of_iso hmatch.symm h⟩ ?_
  exact RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_iso_iff e _

end AlgebraicGeometry.Scheme.Hom
