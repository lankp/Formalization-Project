/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSchemeFinitePresentationInstances.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeFinitePresentation

/-!
# Two instances on the slice at an étale chart

Companions of the instances of
`PropertiesOfAlgebraicSpaces/Spaces/ChartSchemeFinitePresentation.lean`, in the same
slice-as-a-ringed-site spelling: sheafification of abelian sheaves on the slice at a chart, and
the cocontinuity of the functor of the chart-scheme identification.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (U : AlgebraicSpaces B S hS) (W : (smallEtaleRingedSite B S hS U.1 U.2).C)

/-- Sheafification of abelian sheaves on the slice at a chart, in the same slice-as-a-ringed-site
spelling. -/
instance hasSheafify_chartSlice :
    HasSheafify ((smallEtaleRingedSite B S hS U.1 U.2).over W).J AddCommGrpCat.{u} :=
  smallEtaleRingedSite_hasSheafify_over B S hS U.1 U.2 W

end AlgebraicGeometry.Space

end
