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
# Supported quasi-coherent complexes on an algebraic space: imports

The AxiomMath modules through which `FourierMukai/AlgebraicSpace/Supported/` states GL26
Lemma A.9 (`lem:preferred_eq_class`) for a quasi-compact quasi-separated algebraic space `X` and
a closed `T ⊆ |X|` with quasi-compact complement: `D_QCoh(𝒪_X)` and `D_{QCoh,T}(𝒪_X)` as
properties of objects are AxiomMath's `QcohDerived B S hS X` and
`quasicoherentDerivedSupportedOn X T`, and the subject uses by name AxiomMath's theorems 08F3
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

## Implementation notes

The files of the subject use AxiomMath's instance context (the two
`Stacks.Cohomology.SiteModules` abelian instances removed; `HasDerivedCategory.standard`, the
sheafification instances of the small étale site and `pointTopology`, the topology of `|X|`, as
local instances).  With the repository's context of
`FourierMukai/AlgebraicSpace/Categories.lean` (`SheafOfModules.instAbelian` at priority 5000)
the hidden instance arguments of AxiomMath's `QuasicoherentDerivedCategory` are not those of
`Spaces.Dqc X`, and instance search does not see the triangulated structure; in AxiomMath's
context it does.
-/
