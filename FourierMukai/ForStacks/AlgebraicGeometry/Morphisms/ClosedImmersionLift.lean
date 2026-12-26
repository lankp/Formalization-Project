/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme

/-!
# Factoring morphisms from reduced schemes through closed immersions

A morphism from a reduced scheme factors through a closed immersion as soon as it does so on points.

## Main results

* `AlgebraicGeometry.IsClosedImmersion.exists_comp_eq_of_range_subset`: a morphism from a reduced
  scheme factors through a closed immersion containing its image.
* `AlgebraicGeometry.IsClosedImmersion.exists_comp_eq_SpecMap_residue`: a closed immersion into the
  spectrum of a local ring whose image contains the closed point contains the spectrum of the
  residue field as a closed subscheme.

## References

* [Stacks Project, Tag 0356](https://stacks.math.columbia.edu/tag/0356)
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsClosedImmersion

variable {X Y Z : Scheme.{u}}

/-- A morphism `g : Y ⟶ X` from a reduced scheme factors through a closed immersion `c : Z ⟶ X`
whose image contains the image of `g` ([Stacks, Tag 0356]; AxiomMath's
`Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support`). -/
theorem exists_comp_eq_of_range_subset [IsReduced Y] (c : Z ⟶ X) [IsClosedImmersion c] (g : Y ⟶ X)
    (h : Set.range g ⊆ Set.range c) : ∃ l : Y ⟶ Z, l ≫ c = g := by
  obtain ⟨l, hl⟩ := (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support
    c.ker g).2 (h.trans c.range_subset_ker_support)
  refine ⟨l ≫ inv c.toImage, ?_⟩
  have hc : inv c.toImage ≫ c = c.ker.subschemeι :=
    (IsIso.inv_comp_eq _).2 c.toImage_imageι.symm
  rw [Category.assoc, hc, hl]

/-- Let `c : Z ⟶ Spec 𝒪_{X,x}` be a closed immersion whose image contains the closed point.  Then
the closed immersion `Spec κ(x) ⟶ Spec 𝒪_{X,x}` is the composition of a closed immersion
`Spec κ(x) ⟶ Z` with `c`. -/
theorem exists_comp_eq_SpecMap_residue (x : X) (c : Z ⟶ Spec (X.presheaf.stalk x))
    [IsClosedImmersion c] (h : IsLocalRing.closedPoint (X.presheaf.stalk x) ∈ Set.range c) :
    ∃ l : Spec (X.residueField x) ⟶ Z, l ≫ c = Spec.map (X.residue x) ∧ IsClosedImmersion l := by
  obtain ⟨l, hl⟩ := exists_comp_eq_of_range_subset c (Spec.map (X.residue x)) (by
    rintro _ ⟨y, rfl⟩
    rwa [Scheme.SpecMap_residue_apply])
  have : IsClosedImmersion (l ≫ c) := hl ▸ inferInstance
  exact ⟨l, hl, of_comp_isClosedImmersion l c⟩

end AlgebraicGeometry.IsClosedImmersion
