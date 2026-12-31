/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/TorDimensionBaseTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.RelativeTorAmplitudeAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocalTorDimensionCanonicalCertificate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.HomSystem
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.AlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.RestrictionToAnOpen
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.PushforwardOXMod
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOfSheaves.TransportAlongAnIsomorphism
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import SchemeTheory.CohomologyOfSchemes.CompactOpenInduction.Basic
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom

/-!
# Transport of locally finite Tor dimension along an isomorphism of ringed spaces

Let `e : X ≅ Y` be an isomorphism of quasi-compact ringed spaces and `E` an object of `D(𝒪_Y)`. Then
`Le^*E` has locally finite Tor dimension ([Stacks, Tag 08CG]) if and only if `E` has. Tor amplitude
is preserved by derived pullback ([Stacks, Tag 09U8]), which is applied to `e` and to its inverse.

## Main definitions

* `DCAG.Cohomology.TorAmplitude.derivedPullbackHomCompInvIso`: the derived pullbacks along the
  two directions of an isomorphism of ringed spaces cancel.

## Main results

* `DCAG.Cohomology.TorAmplitude.hasFiniteTorDimension_derivedPullback_iso_iff`: `Le^*E`
  has finite Tor dimension if and only if `E` has.
* `DCAG.Cohomology.TorAmplitude.compactSpace_of_iso`: an isomorphism of ringed spaces is a
  homeomorphism of the underlying spaces, so quasi-compactness passes along it.
* `DCAG.Cohomology.TorAmplitude.locallyHasFiniteTorDimension_derivedPullback_iso_iff`:
  the same for locally finite Tor dimension, on a quasi-compact space.
* `AlgebraicGeometry.RingedSpace.compactSpace_inverseImage`: an inverse-image ringed space is
  quasi-compact when its space is, the space being unchanged.
* `AlgebraicGeometry.RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_iso_iff`:
  the same for the canonical family of derived tensor products.

## References

* [Stacks, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks, Tag 09U8](https://stacks.math.columbia.edu/tag/09U8)
* [Stacks, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
* [Stacks, Tag 0DHY](https://stacks.math.columbia.edu/tag/0DHY)
* [Stacks, Tag 0DI8](https://stacks.math.columbia.edu/tag/0DI8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

namespace DCAG.Cohomology.TorAmplitude

universe u

attribute [local instance] HasDerivedCategory.standard

section Transport

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (e : X ≅ Y)

/-- The derived pullbacks along the two directions of an isomorphism of ringed spaces cancel.
`Le^* ⋙ L(e⁻¹)^* ≅ 𝟭`, by the composition coherence of [Stacks, Tag 0D5S] at the factorisation
`e⁻¹ ≫ e = 𝟙` and the unit coherence `L(𝟙)^* ≅ 𝟭`. -/
def derivedPullbackHomCompInvIso :
    derivedPullback e.hom ⋙ derivedPullback e.inv ≅
      𝟭 (DerivedCategory (OXMod.{u} Y)) :=
  DCAG.DerivedPullback.factorIso e.inv e.hom (𝟙 Y) e.inv_hom_id ≪≫
    DCAG.Cohomology.DerivedPushforwardAssociativity.derivedPullbackIdIso Y

/-- Finite Tor dimension transports along an isomorphism of ringed spaces.  Finite Tor
dimension is Tor amplitude in some interval, and the interval is not changed by the transport. -/
theorem hasFiniteTorDimension_derivedPullback_iso_iff (E : DerivedCategory (OXMod.{u} Y)) :
    HasFiniteTorDimension X ((derivedPullback e.hom).obj E) ↔ HasFiniteTorDimension Y E :=
  exists_congr fun a ↦ exists_congr fun b ↦
    DCAG.Cohomology.TransportAlongIso.hasTorAmplitude_derivedPullback_iff e E a b

include e in
/-- An isomorphism of ringed spaces is a homeomorphism of the underlying spaces, so
quasi-compactness passes along it.  The forgetful functor to topological spaces carries the
isomorphism to an isomorphism of `TopCat`, hence to a homeomorphism. -/
theorem compactSpace_of_iso [CompactSpace X.carrier] : CompactSpace Y.carrier := by
  have h : CompactSpace ((AlgebraicGeometry.SheafedSpace.forget CommRingCat.{u}).obj X) :=
    inferInstanceAs (CompactSpace X.carrier)
  exact (TopCat.homeoOfIso
    ((AlgebraicGeometry.SheafedSpace.forget CommRingCat.{u}).mapIso e)).compactSpace

open AlgebraicGeometry.AffineRelativeTorAmplitude
  (locallyHasFiniteTorDimension_iff_hasFiniteTorDimension) in
/-- Locally finite Tor dimension transports along an isomorphism of a quasi-compact ringed
space.  For `e : X ≅ Y` with `X` quasi-compact and `E` in `D(𝒪_Y)`, the derived pullback `Le^*E`
locally has finite Tor dimension on `X` exactly when `E` does on `Y`. -/
theorem locallyHasFiniteTorDimension_derivedPullback_iso_iff [CompactSpace X.carrier]
    (E : DerivedCategory (OXMod.{u} Y)) :
    LocallyHasFiniteTorDimension X ((derivedPullback e.hom).obj E) ↔
      LocallyHasFiniteTorDimension Y E := by
  have hY := compactSpace_of_iso e
  have hX := locallyHasFiniteTorDimension_iff_hasFiniteTorDimension
    (X := X) ((derivedPullback e.hom).obj E)
  have hYiff := locallyHasFiniteTorDimension_iff_hasFiniteTorDimension (X := Y) E
  exact hX.trans ((hasFiniteTorDimension_derivedPullback_iso_iff e E).trans hYiff.symm)

end Transport

end DCAG.Cohomology.TorAmplitude

namespace AlgebraicGeometry.RingedSpace

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The inverse-image ringed space has the same underlying topological space, so it is
quasi-compact as soon as that space is. -/
instance compactSpace_inverseImage (X : RingedSpace.{u, u}) {Z : TopCat.{u}}
    (i : Z ⟶ X.carrier) [CompactSpace Z] :
    CompactSpace (RingedSpace.inverseImage X i).carrier :=
  inferInstanceAs (CompactSpace Z)

/-- Let `e : X ≅ Y` be an isomorphism of quasi-compact ringed spaces. An object of `D(𝒪_Y)` has
locally finite Tor dimension if and only if its derived pullback to `X` has. -/
theorem locallyHasFiniteTorDimension_canonicalCertificate_iso_iff
    {X Y : RingedSpace.{u, u}} (e : X ≅ Y) [CompactSpace X.carrier]
    (E : DerivedCategory (OXMod.{u, u} Y)) :
    LocallyHasFiniteTorDimension X (canonicalCertifiedDerivedSheafTensoringFamily X)
        ((derivedPullback e.hom).obj E) ↔
      LocallyHasFiniteTorDimension Y (canonicalCertifiedDerivedSheafTensoringFamily Y) E :=
  (locallyHasFiniteTorDimension_canonicalCertificate_iff X _).trans
    ((DCAG.Cohomology.TorAmplitude.locallyHasFiniteTorDimension_derivedPullback_iso_iff e
        E).trans
      (locallyHasFiniteTorDimension_canonicalCertificate_iff Y E).symm)

end AlgebraicGeometry.RingedSpace
