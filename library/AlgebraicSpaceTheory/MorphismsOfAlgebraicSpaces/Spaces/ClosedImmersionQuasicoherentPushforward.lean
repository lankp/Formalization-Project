/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionQuasicoherentPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FinitePushforwardFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic

/-!
# Direct images of quasi-coherent modules along closed immersions

The direct image of a quasi-coherent module along a closed immersion of algebraic spaces is
quasi-coherent.

## References

* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 07U2](https://stacks.math.columbia.edu/tag/07U2)
* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : AlgebraicSpaces B S hS}

/-- The direct image of a quasi-coherent module along a closed immersion of algebraic spaces is
quasi-coherent. -/
@[stacks 03M9 "the direct image along a closed immersion of algebraic spaces"]
theorem isQuasicoherentOnSite_modulePushforward_of_isClosedImmersion (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (G : Modules.{u, u} B S hS Z.1 Z.2)
    (hG : G.IsQuasicoherentOnSite) :
    ((modulePushforward B S hS i).obj G).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isCartesianOnAffineCharts _
    (IsCartesianOnAffineCharts.of_iso ((modulePushforwardChartIso B S hS i hi.rep).app G).symm
      (isCartesianOnAffineCharts_smallBaseChangeModulePushforward_of_isAffineHom i hi.rep
        (isAffineHom_of_isClosedImmersion B S hS i.hom hi)
        (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS Z.1 Z.2 G hG)))

end AlgebraicGeometry.Space

end
