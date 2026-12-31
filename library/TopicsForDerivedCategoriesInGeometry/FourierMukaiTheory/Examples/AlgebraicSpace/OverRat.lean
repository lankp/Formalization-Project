/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionSurjectiveOnPointsIso
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SpectrumOfCountableRing
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SectionOpenImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.SmoothMonomorphismOpenImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.IndQuasiAffineFpqcSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OverRat.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionCoverRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceDeterminedByPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import Preliminaries.Categories.Monoidal.ActionGroupoid
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical

/-!
# Examples of algebraic spaces over the rational numbers

The notion `DCAG.AlgebraicSpace.IsOverRat` ([Lan26m, Section 2]) holds for the spectrum of
`ℚ` and fails for the spectrum of the field with `p` elements.  Both schemes lie in every big fppf
site, since their rings are countable, and each is taken over itself.

## Main results

* `DCAG.Examples.isOverRat_spec_rat`: the spectrum of `ℚ` is over `ℚ`.
* `DCAG.Examples.not_isOverRat_fieldSpace`: the spectrum of a field of positive
  characteristic is not over `ℚ`.
* `DCAG.Examples.not_isOverRat_spec_zmod`: for example that of the field with `p` elements.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Section 2.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.Examples

open DCAG.AlgebraicSpace

/-- The spectrum of `ℚ`, as an algebraic space over itself, is over `ℚ`. -/
theorem isOverRat_spec_rat (B : BigFppfSite.{u}) :
    IsOverRat (fieldSpace (contains_spec_of_countable B (ULift.{u} ℚ))
      (contains_spec_of_countable B (ULift.{u} ℚ)) (𝟙 _)) :=
  have : CharZero (ULift.{u} ℚ) := CharP.charP_to_charZero _
  isOverRat_fieldSpace

/-- The spectrum of a field of positive characteristic is not over `ℚ`. -/
theorem not_isOverRat_fieldSpace {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S} : ¬ IsOverRat (fieldSpace hS hk σ) := fun h ↦ by
  have h₁ : IsUnit (p : Γ(Spec (.of k), ⊤)) :=
    h.isUnit_natCast (T := fieldObject hS hk σ) (𝟙 _) (Fact.out : p.Prime).pos
  have h₂ := h₁.map (Scheme.ΓSpecIso (.of k)).hom.hom
  rw [map_natCast] at h₂
  exact h₂.ne_zero (CharP.cast_eq_zero k p)

/-- The spectrum of the field with `p` elements, as an algebraic space over itself, is not
over `ℚ`. -/
theorem not_isOverRat_spec_zmod (B : BigFppfSite.{u}) (p : ℕ) [Fact p.Prime] :
    ¬ IsOverRat (fieldSpace (contains_spec_of_countable B (ULift.{u} (ZMod p)))
      (contains_spec_of_countable B (ULift.{u} (ZMod p))) (𝟙 _)) :=
  not_isOverRat_fieldSpace p

end DCAG.Examples
