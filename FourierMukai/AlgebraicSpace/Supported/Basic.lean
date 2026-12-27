/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.DqcFunctors.Defs
public import FourierMukai.AlgebraicSpace.Functors
public import FourierMukai.AlgebraicSpace.InternalHom.Defs
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentWeakSerre
public import StacksFrontier.CategoryTheory.Triangulated.CompactObjects.ThickSubcategory
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedDirectSums
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedQuasicoherentDerived
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedPerfectGenerator
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedCompactPerfect
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedPerfectClassicalGenerator
public import StacksFrontier.AlgebraicGeometry.Spaces.AbsolutelyQuasiSeparatedAffine
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteEtaleAtlasQuasiSeparated

/-!
# Supported quasi-coherent complexes on an algebraic space

The AxiomMath modules on which `FourierMukai/AlgebraicSpace/Supported/` rests, for a quasi-compact
quasi-separated algebraic space `X` and a closed `T ⊆ |X|` with quasi-compact complement:
`D_QCoh(𝒪_X)` and `D_{QCoh,T}(𝒪_X)` as properties of objects are AxiomMath's `QcohDerived B S hS X`
and `quasicoherentDerivedSupportedOn X T`, and the subject uses by name AxiomMath's theorems 08F3
(`AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse`), the remark
before 0AED (`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`,
`AlgebraicGeometry.Space.isClosedUnderColimitsOfShape_quasicoherentDerivedSupportedOn`), 0AEC
(`AlgebraicGeometry.Space.exists_isPerfect_generator_of_supported`), 0AED
(`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported`), 0GFD
(`AlgebraicGeometry.Space.triangEnvelope_singleton_eq_isPerfect_of_supported`), and 03JX with 03BS
(`AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine`).

## Main results

* `isClosedUnderIsomorphisms_dqc`: `D_qc(X)` is closed under isomorphisms.
* `isTriangulated_dqcSupported`: `D_{qc,T}(X)` is a triangulated subcategory of `D(𝒪_X)`.

## Implementation notes

This file, about `Dqc` and `DqcSupported`, uses the instance context of
`FourierMukai/AlgebraicSpace/DerivedCategory/Defs.lean` (`SheafOfModules.instAbelian` at priority
5000).  The files about AxiomMath's `QuasicoherentDerivedCategory` (`CompactGeneration`,
`PullbackPushforward`, …) use AxiomMath's context: the two `Stacks.Cohomology.SiteModules` abelian
instances removed; `HasDerivedCategory.standard`, the sheafification instances of the small étale
site and `pointTopology`, the topology of `|X|`, as local instances.  Only there does instance
search find the triangulated structure of that category.

## References

* [Stacks, Tag 0AED], the remark before it
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.AlgebraicSpace

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `D_qc(X)` is closed under isomorphisms.  This is AxiomMath's instance for `QcohDerived`, stated
for `Dqc`, for which instance search does not find it. -/
instance isClosedUnderIsomorphisms_dqc (X : AlgebraicSpaces B S hS) :
    (Dqc X).IsClosedUnderIsomorphisms :=
  inferInstanceAs (QcohDerived B S hS X).IsClosedUnderIsomorphisms

/-- `D_{qc,T}(X)` is a triangulated subcategory of `D(𝒪_X)`: it is the intersection of `D_qc(X)`
(`Dqc_isTriangulated`) and of the complexes supported on `T` (AxiomMath's
`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`). -/
instance isTriangulated_dqcSupported (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) :
    (DqcSupported X T).IsTriangulated :=
  let P : ObjectProperty (D B S hS X) := Space.CohomologySupportedOn.{u, u} B S hS X.1 X.2 T
  have : P.IsTriangulated := isTriangulated_cohomologySupportedOn X T
  inferInstanceAs (Dqc X ⊓ P).IsTriangulated

end FourierMukai.AlgebraicSpace
