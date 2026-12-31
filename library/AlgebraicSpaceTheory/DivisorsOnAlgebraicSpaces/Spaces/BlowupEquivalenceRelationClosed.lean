/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupEquivalenceRelationClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupEquivalenceRelationTransitivity

/-!
# The blowup of an algebraic space in a closed subspace

The blowup of an algebraic space `X` in a closed subspace `Z` is the quotient of the relative `Proj`
of the Rees algebra on an étale presentation of `X`. Its morphism to `X` and its exceptional divisor
come with it.

## Main definitions

* `AlgebraicGeometry.Space.blowUpAlong'` is the blowup of `X` in `Z`.
* `AlgebraicGeometry.Space.blowUpAlongHom'` is its morphism to `X`.
* `AlgebraicGeometry.Space.exceptionalDivisor'` is its exceptional divisor.

## Implementation notes

The three containments `hcU`, `hcR` and `hcRR` say that the relative `Proj` over the presentation
are objects of the chosen site.

## References

* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
* [Stacks Project, Tag 084C](https://stacks.math.columbia.edu/tag/084C)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}
  (Z : ClosedSubspaces B S hS X.obj) (P : Presentation B S hS X.obj X.property)
  (hcU : B.Contains (reesChartSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).relativeProj)
  (hcR : B.Contains (reesRelationSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).relativeProj)
  (hcRR : B.Contains (reesDoubleSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).relativeProj)

/-- The blowup of an algebraic space `X` in a closed subspace `Z`. -/
@[stacks 085Q "the blowup"]
def blowUpAlong' : AlgebraicSpaces B S hS :=
  blowUpAlong Z P hcU hcR
    (isEquivalenceRelation_post_reesProj (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hcU hcR hcRR)

/-- The morphism from the blowup of `X` in `Z` to `X`. -/
@[stacks 085Q "the morphism to `X`"]
def blowUpAlongHom' : blowUpAlong' Z P hcU hcR hcRR ⟶ X :=
  blowUpAlongHom Z P hcU hcR
    (isEquivalenceRelation_post_reesProj (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hcU hcR hcRR)

/-- The exceptional divisor of the blowup of `X` in `Z`, the inverse image of `Z`. -/
@[stacks 085Q "the exceptional divisor"]
def exceptionalDivisor' : ClosedSubspaces B S hS (blowUpAlong' Z P hcU hcR hcRR).obj :=
  exceptionalDivisor Z P hcU hcR
    (isEquivalenceRelation_post_reesProj (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hcU hcR hcRR)

end AlgebraicGeometry.Space

end
