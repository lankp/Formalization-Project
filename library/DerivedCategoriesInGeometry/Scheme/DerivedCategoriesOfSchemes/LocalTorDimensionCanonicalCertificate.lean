/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/LocalTorDimensionCanonicalCertificate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionCanonicalCertificate
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero

/-!
# Locally finite Tor dimension and the choice of derived tensor products

An object `E` of `D(𝒪_X)` locally has finite Tor dimension if `X` has an open covering on whose
members `E` has finite Tor dimension ([Stacks, Tag 08CG], part (3)).  The definition refers either
to a given derived tensor product on each open subspace or to the canonical ones, constructed from
K-flat resolutions ([Stacks, Tag 06YU]).  The two conditions agree if the given tensor products are
the canonical ones.

## Main results

* `AlgebraicGeometry.RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_iff`: the two
  conditions agree for the family of canonical derived tensor products.
* `AlgebraicGeometry.RingedSpace.locallyHasFiniteTorDimension_iff_of_tensor_eq`: they agree for
  every family with the same bifunctors.

## References

* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect AlgebraicGeometry

universe d d' u

namespace AlgebraicGeometry.RingedSpace

/-! ### Exactness of restriction to an open subspace -/

section Restriction

variable (X : RingedSpace.{u, u}) (U : Opens X.carrier)

/-- Restriction of modules to an open subspace is left exact. -/
local instance pseudoCoherenceRestrictModules_preservesFiniteLimits :
    PreservesFiniteLimits (restrictModules.{u, u, u} X U) :=
  AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteLimits X U

/-- Restriction of modules to an open subspace is right exact. -/
local instance pseudoCoherenceRestrictModules_preservesFiniteColimits :
    PreservesFiniteColimits (restrictModules.{u, u, u} X U) :=
  AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteColimits X U

end Restriction

/-! ### Locally finite Tor dimension -/

section Local

variable (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u, u} X)]
  [∀ U : Opens X.carrier,
    HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]

/-- For the family of canonical derived tensor products, the condition that `E` locally has finite
Tor dimension is `DCAG.Cohomology.TorAmplitude.LocallyHasFiniteTorDimension`. -/
theorem locallyHasFiniteTorDimension_canonicalCertificate_iff
    (E : DerivedCategory (OXMod.{u, u} X)) :
    LocallyHasFiniteTorDimension X (canonicalCertifiedDerivedSheafTensoringFamily X) E ↔
      DCAG.Cohomology.TorAmplitude.LocallyHasFiniteTorDimension X E :=
  Iff.rfl

/-- The condition that `E` locally has finite Tor dimension for a family `D` of derived tensor
products whose bifunctors are the canonical ones is
`DCAG.Cohomology.TorAmplitude.LocallyHasFiniteTorDimension`. -/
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
