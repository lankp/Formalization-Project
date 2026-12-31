/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/MinimalFibreDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteFlatChartRepresentable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeClosedStratification
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteMorphismSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ImageRepresentableInduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceDeterminedByPoints
public import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono

/-!
# The least bound on the degrees of the fibres of a chart

## Main results

* `AlgebraicGeometry.Space.exists_minimal_closedChain_isFiniteLocallyFreeOfRank`: the
  stratification of an algebraic space by the degrees of the fibres of a chart, up to the largest
  degree that occurs.

## References

* [Stacks Project, Tag 07S8](https://stacks.math.columbia.edu/tag/07S8)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `g : W ⟶ X` be flat, locally of finite presentation, separated and locally quasi-finite with
universally bounded fibres, and let `X` be nonempty. There are `d` and closed subsets `∅ = Z 0 ⊆ Z 1
⊆ … ⊆ Z (d + 1) = |X|` with `Z d ≠ |X|` such that `Z (r + 1) ∖ Z r` is the locus over which `g` is
finite locally free of rank `r`. -/
theorem exists_minimal_closedChain_isFiniteLocallyFreeOfRank
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (W : BigFppfOver B S hS)
    (g : yoneda.obj W ⟶ X) (hX : IsAlgebraicSpace B S hS X)
    (hflat : IsFlat B S hS g) (hlfp : IsLocallyOfFinitePresentation B S hS g)
    (hsep : IsSeparated B S hS g) (hlqf : IsLocallyQuasiFinite B S hS g)
    (hbound : HasUniversallyBoundedFibers B S hS W g) (hne : Nonempty (points B S hS X)) :
    ∃ (d : ℕ) (Z : ℕ → Set (points B S hS X)), Z 0 = ∅ ∧ (∀ r, IsClosed (Z r)) ∧ Monotone Z ∧
      Z (d + 1) = Set.univ ∧ Z d ≠ Set.univ ∧
      ∀ r : ℕ, r ≤ d → ∀ (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hm : T ⟶ X),
        IsAlgebraicSpace B S hS T →
        ∀ (Pp : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (pr₁ : Pp ⟶ yoneda.obj W) (pr₂ : Pp ⟶ T),
          IsPullback pr₁ pr₂ g hm →
          ((MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
              (BigFppfOver.toScheme B S hS)).presheaf pr₂ ↔
            Set.range (pointsMap B S hS T hm) ⊆ Z (r + 1) \ Z r) := by
  obtain ⟨n, Z, hZ0, hZcl, hZmono, hZuniv, hZchar⟩ :=
    exists_closedChain_isFiniteLocallyFreeOfRank B S hS X W g hX hflat hlfp hsep hlqf hbound
  have hex : ∃ m : ℕ, Z (m + 1) = Set.univ := ⟨n, hZuniv⟩
  classical
  refine ⟨Nat.find hex, Z, hZ0, hZcl, hZmono, Nat.find_spec hex, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · obtain ⟨p⟩ := hne
      rw [h0, hZ0]
      intro hcontra
      rw [Set.eq_univ_iff_forall] at hcontra
      exact hcontra p
    · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by lia⟩
      rw [hk]
      exact Nat.find_min hex (by lia)
  · exact fun r hr ↦ hZchar r (le_trans hr (Nat.find_le hZuniv))

end AlgebraicGeometry.Space

end
