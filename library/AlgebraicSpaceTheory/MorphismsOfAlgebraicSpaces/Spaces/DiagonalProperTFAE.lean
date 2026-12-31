/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DiagonalProperTFAE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable

/-!
# Separatedness and properness of the diagonal

## Main results

* `AlgebraicGeometry.Space.isSeparated_tfae_diagonal`: `f` is separated, `Δ_f` is universally closed
  and `Δ_f` is proper are equivalent.

## References

* [Stacks Project, Tag 04Y0](https://stacks.math.columbia.edu/tag/04Y0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 04Y0.** For a morphism `f` of algebraic spaces the following are equivalent: `f` is
separated; `Δ_f` is universally closed; `Δ_f` is proper. -/
@[stacks 04Y0]
theorem isSeparated_tfae_diagonal (f : X ⟶ Y) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) :
    List.TFAE [IsSeparated B S hS f,
      UniversallyClosed B S hS (pullback.diagonal f),
      IsProper B S hS (pullback.diagonal f)] := by
  tfae_have 1 → 3 := isProper_diagonal_of_isSeparated B S hS hX hY f
  tfae_have 3 → 2 := fun h ↦ h.2.2
  tfae_have 2 → 1 := fun h ↦
    isSeparated_of_diagonal_charts B S hS f
      (presheaf_locallyOfFiniteType_pullbackDiagonal B S hS f hX)
      (presheaf_universallyClosed_of_universallyClosed B S hS
        (relativelyRepresentable_pullbackDiagonal B S hS f hX) h)
  tfae_finish

end AlgebraicGeometry.Space

end
