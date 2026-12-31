/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.DerivedQuasiCoherentCompactGeneration
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.SchemeComparisonTriangulated

/-!
# Generators of `D_qc` of a scheme: affine schemes

For an affine scheme `T` of the big fppf site, a compact generator of `D_{QCoh}(𝒪_T)` is a
generator of `D_qc` of the algebraic space `h_T` it represents, in both senses of the word; and
`D_qc(Spec ℤ)` has a compact generator at every model of the derived category.

## Main results

* `DCAG.Examples.derivedQuasiCoherent_compactlyGenerated_nonVacuity`: `D_{QCoh}(Spec ℤ)` has a
  compact generator at an arbitrary model of the derived category ([GL26, Example 2.2] with full
  support).
* `DCAG.Examples.quasiCoherentSupportedEquivalence_generator_nonVacuity`: non-vacuity of
  the correspondence of generators.

## References

* [GL26] Example 2.2.
-/

public section

universe w u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry AlgebraicGeometry.Space DCAG.WeakApproximability
open DCAG.AlgebraicSpace DCAG.Duality

/-- **Non-vacuity of [GL26, Example 2.2] for `Z = X` at an arbitrary model**: `Spec ℤ` is
quasi-compact and quasi-separated, and `D_qc(Spec ℤ)` has small direct sums and a compact object
whose shifts detect zero objects. -/
theorem derivedQuasiCoherent_compactlyGenerated_nonVacuity
    [HasDerivedCategory.{w} (SheafOfModules.{0} (Spec (CommRingCat.of ℤ)).ringCatSheaf)] :
    HasCoproducts.{0} (derivedQuasiCoherent (Spec (CommRingCat.of ℤ))).FullSubcategory ∧
      ∃ P : (derivedQuasiCoherent (Spec (CommRingCat.of ℤ))).FullSubcategory,
        IsCompactObject.{0} P ∧ IsZeroDetecting P :=
  let ⟨hco, ⟨P, _, hPc, hPg, _⟩, _⟩ := derivedQuasiCoherent_compactlyGenerated _
  ⟨hco, P, hPc, hPg⟩

section Comparison

attribute [local instance] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of the correspondence of generators**: for an affine scheme `T` of the site and
`Z = T` there is an object of `D_{QCoh,Z}(𝒪_T)` whose shifts detect zero objects, whose image in
`D_{qc,Z'}(h_T)` has the same property, and such that the thick envelope of the image is the
subcategory of compact objects of `D_{qc,Z'}(h_T)`. -/
theorem quasiCoherentSupportedEquivalence_generator_nonVacuity (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] :
    ∃ G : QuasiCoherentSupportedDerivedCategory ((BigFppfOver.toScheme B S hS).obj T) Set.univ,
      IsZeroDetecting G ∧
        IsZeroDetecting ((quasiCoherentSupportedEquivalence T Set.univ).functor.obj G) ∧
          (ObjectProperty.singleton
            ((quasiCoherentSupportedEquivalence T Set.univ).functor.obj G)).triangEnvelope =
              IsCompactObject.{u} (C := DqcZ (representedSpace T)
                (schemePointsHomeomorph B S hS T ⁻¹' Set.univ)) := by
  obtain ⟨_, ⟨G, _, _, hG, hG'⟩, _⟩ := quasiCoherentSupported_compactlyGenerated
    ((BigFppfOver.toScheme B S hS).obj T) Set.univ isClosed_univ (by simp)
  exact ⟨G, hG, (isZeroDetecting_quasiCoherentSupportedEquivalence_functor_obj_iff T _ G).2 hG,
    (triangEnvelope_quasiCoherentSupportedEquivalence_functor_obj_eq_isCompactObject_iff
      T _ G).2 hG'⟩

end Comparison

end DCAG.Examples
