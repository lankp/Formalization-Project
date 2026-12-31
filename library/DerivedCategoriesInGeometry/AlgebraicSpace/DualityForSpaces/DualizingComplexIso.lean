/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualizingComplexEtaleCharts

/-!
# Dualizing complexes on algebraic spaces are invariant under isomorphism

The property of being a dualizing complex on a locally Noetherian algebraic space depends only on
the isomorphism class of the complex.

## Main results

* `AlgebraicGeometry.Space.IsDualizingComplexOnSpace.of_iso`: a complex isomorphic to a dualizing
  complex on a locally Noetherian algebraic space is dualizing.

## References

* [Stacks Project, Tag 0E4Z](https://stacks.math.columbia.edu/tag/0E4Z)
-/

public section

open CategoryTheory

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hX : IsAlgebraicSpace B S hS X}
  {hN : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)}

/-- A complex isomorphic to a dualizing complex on a locally Noetherian algebraic space is a
dualizing complex. -/
theorem IsDualizingComplexOnSpace.of_iso {K L : QuasicoherentDerivedCategory.{u, u} B S hS X hX}
    (e : K ≅ L) (hK : IsDualizingComplexOnSpace B S hS X hX hN K) :
    IsDualizingComplexOnSpace B S hS X hX hN L := fun U φ hφ ↦ by
  obtain ⟨ω, hω, ⟨i⟩⟩ := hK U φ hφ
  exact ⟨ω, hω, ⟨((representedChartDerivedRestriction B S hS hX U φ
    (isEtale_of_presheaf_etale B S hS hφ)).mapIso ((ObjectProperty.ι _).mapIso e)).symm ≪≫ i⟩⟩

end AlgebraicGeometry.Space
