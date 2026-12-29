/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/LocalTorDimensionCanonicalCertificate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionCanonicalCertificate

/-!
# Locally finite Tor dimension at the canonical certificate

Locally finite Tor dimension (part (3) of Stacks 08CG) has two forms:
`AlgebraicGeometry.RingedSpace.LocallyHasFiniteTorDimension` asks finite Tor dimension on each
member of an open covering against a *certificate* for the derived tensor product, and
`DCAG.Cohomology.TorAmplitude.LocallyHasFiniteTorDimension` asks it against the derived tensor
product of Stacks 06YU. The first restricts `E` with
`AlgebraicGeometry.RingedSpace.derivedRestrictModules`, the second with
`AlgebraicGeometry.RingedSpace.PseudoCoherence.restrictModules |>.mapDerivedCategory`.

This file shows that these two restriction functors are equal, and that the two forms of
locally finite Tor dimension agree at the canonical certificate family.

## Main results

* `AlgebraicGeometry.RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_iff`: at the
  canonical certificate family, locally finite Tor dimension is the pinned locally finite Tor
  dimension of `DCAG.Cohomology.TorAmplitude`.
* `AlgebraicGeometry.RingedSpace.locallyHasFiniteTorDimension_iff_of_tensor_eq`: the same for any
  family of certificates whose underived tensor products are the genuine ones.

## Implementation notes

All universes of the ringed space and the module universe are equal: at that universe pattern
both spellings of the category of `𝒪_X`-modules are the same type.

## References

* [Stacks Project, Definition 20.48.1 (Tag 08CG)](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 08C9](https://stacks.math.columbia.edu/tag/08C9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect AlgebraicGeometry

universe d d' u

namespace AlgebraicGeometry.RingedSpace

/-! ### The two spellings of restriction to an open subspace -/

section Restriction

variable (X : RingedSpace.{u, u}) (U : Opens X.carrier)

/-- Restriction to an open subspace preserves finite limits, at the
`AlgebraicGeometry.RingedSpace.PseudoCoherence` spelling. -/
local instance pseudoCoherenceRestrictModules_preservesFiniteLimits :
    PreservesFiniteLimits (PseudoCoherence.restrictModules.{u, u} X U) :=
  DCAG.StrictlyPerfect.LocalRepresentation.restrictModules_preservesFiniteLimits X U

/-- Restriction to an open subspace preserves finite colimits, at the
`AlgebraicGeometry.RingedSpace.PseudoCoherence` spelling. -/
local instance pseudoCoherenceRestrictModules_preservesFiniteColimits :
    PreservesFiniteColimits (PseudoCoherence.restrictModules.{u, u} X U) :=
  DCAG.StrictlyPerfect.LocalRepresentation.restrictModules_preservesFiniteColimits X U

end Restriction

/-! ### Part (3) of Stacks 08CG at the canonical certificate -/

section Local

variable (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u, u} X)]
  [∀ U : Opens X.carrier,
    HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]

/-- At the canonical certificate family, `E` has locally finite Tor dimension if and only if it
has locally finite Tor dimension in the sense of `DCAG.Cohomology.TorAmplitude`. -/
theorem locallyHasFiniteTorDimension_canonicalCertificate_iff
    (E : DerivedCategory (OXMod.{u, u} X)) :
    LocallyHasFiniteTorDimension X (canonicalCertifiedDerivedSheafTensoringFamily X) E ↔
      DCAG.Cohomology.TorAmplitude.LocallyHasFiniteTorDimension X E :=
  Iff.rfl

/-- For a family `D` of certificates whose underived tensor products are those of the canonical
certificates, `E` has locally finite Tor dimension against `D` if and only if it has locally
finite Tor dimension in the sense of `DCAG.Cohomology.TorAmplitude`. -/
theorem locallyHasFiniteTorDimension_iff_of_tensor_eq
    (D : ∀ U : Opens X.carrier,
      CertifiedDerivedSheafTensoring.{d', u} (X.restrict U.isOpenEmbedding))
    (h : ∀ U : Opens X.carrier,
      (D U).tensor = (canonicalCertifiedDerivedSheafTensoringFamily X U).tensor)
    (E : DerivedCategory (OXMod.{u, u} X)) :
    LocallyHasFiniteTorDimension X D E ↔
      DCAG.Cohomology.TorAmplitude.LocallyHasFiniteTorDimension X E :=
  (locallyHasFiniteTorDimension_congr X D (canonicalCertifiedDerivedSheafTensoringFamily X) h
      E).trans
    (locallyHasFiniteTorDimension_canonicalCertificate_iff X E)

end Local

end AlgebraicGeometry.RingedSpace

end
