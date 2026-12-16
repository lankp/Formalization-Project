/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.DqcFunctors
import StacksFrontier.CategoryTheory.Triangulated.CompactObjects.ThickSubcategory
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedDirectSums
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedQuasicoherentDerived
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedPerfectGenerator
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedCompactPerfect
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedPerfectClassicalGenerator
import StacksFrontier.AlgebraicGeometry.Spaces.AbsolutelyQuasiSeparatedAffine
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteEtaleAtlasQuasiSeparated
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DetectingBoundedBelow
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectRetract

/-!
# Supported quasi-coherent complexes on an algebraic space: spelling

The two properties of objects through which `FourierMukai/AlgebraicSpace/Supported/` states
GL26 Lemma A.9 (`lem:preferred_eq_class`) for a quasi-compact quasi-separated algebraic space
`X` and a closed `T ⊆ |X|` with quasi-compact complement, in AxiomMath's spelling, together
with the AxiomMath modules whose theorems the subject uses by name: 08F3
(`AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse`), the remark
before 0AED (`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`,
`AlgebraicGeometry.Space.isClosedUnderColimitsOfShape_quasicoherentDerivedSupportedOn`), 0AEC
(`AlgebraicGeometry.Space.exists_isPerfect_generator_of_supported`), 0AED
(`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported`), 0GFD
(`AlgebraicGeometry.Space.triangEnvelope_singleton_eq_isPerfect_of_supported`), 03JX and 03BS
(`AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine`), 0GFI
(`AlgebraicGeometry.Space.exists_isGE_of_lowHomVanishingOnCompact`), 08G5 with 08GP
(`AlgebraicGeometry.Space.exists_isLE_of_isPerfect`) and 09IV
(`AlgebraicGeometry.Space.exists_isPerfect_retract_restrict_of_supported`).

## Main definitions

* `qcohDerived X`: `D_QCoh(𝒪_X)` as a property of objects of `D(𝒪_X)`;
* `qcSupportedOn X T`: `D_{QCoh,T}(𝒪_X)` as a property of objects of `D_QCoh(𝒪_X)`.

## Implementation notes

The instance context is AxiomMath's, copied from the AxiomMath files (the two
`Stacks.Cohomology.SiteModules` abelian instances removed; `HasDerivedCategory.standard`, the
sheafification instances of the small étale site and `pointTopology`, the topology of `|X|`, as
local instances).  With the repository's context of
`FourierMukai/AlgebraicSpace/Categories.lean` (`SheafOfModules.instAbelian` at priority 5000)
the hidden instance arguments of AxiomMath's `QuasicoherentDerivedCategory` are not those of
`Spaces.Dqc X`, and instance search does not see the triangulated structure; in AxiomMath's
context it does.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Supported

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

section Spelling

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`D_QCoh(𝒪_X)`** as a property of objects of `D(𝒪_X)`, in AxiomMath's spelling (the
body of AxiomMath's `QcohDerived`, and the property whose full subcategory is
`QuasicoherentDerivedCategory`). -/
abbrev qcohDerived (X : AlgebraicSpaces B S hS) :
    ObjectProperty (DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)) :=
  DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)))

/-- **`D_{QCoh,T}(𝒪_X)`** as a property of objects of `D_QCoh(𝒪_X)`: all cohomology sheaves
supported on `T` (Stacks 08GF).  This is the body of AxiomMath's abbreviation
`AlgebraicGeometry.Space.quasicoherentDerivedSupportedOn X T`
(`Spaces/Perfect/SupportedQuasicoherentDerived.lean`, outside the import list). -/
abbrev qcSupportedOn (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) :
    ObjectProperty (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :=
  ObjectProperty.inverseImage (CohomologySupportedOn B S hS X.1 X.2 T) (ObjectProperty.ι _)

end Spelling

end RelativeFM.Spaces.Supported
