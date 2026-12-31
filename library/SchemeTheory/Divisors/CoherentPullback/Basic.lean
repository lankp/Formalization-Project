/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentPullback/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.ModulesOnSites.Differentials
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic

/-!
# Pullback of coherent modules

## Main results

* `AlgebraicGeometry.isCoherent_pullback`: the pullback of a coherent module to a locally
  Noetherian scheme is coherent.

## References

* [Stacks Project, Tag 0EBF](https://stacks.math.columbia.edu/tag/0EBF)
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The pullback of a coherent module along a morphism of schemes with locally Noetherian source is
coherent. -/
@[stacks 0EBF "coherence of the pullback", stacks 0FVI "part (2): coherence of the base change",
  stacks 02RE "part (2): pullback coherence"]
theorem isCoherent_pullback
    {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    (f : X ⟶ Y) (G : Y.Modules) [G.IsCoherent] :
    ((Scheme.Modules.pullback f).obj G).IsCoherent := by
  have hGfp : G.IsFinitePresentation := SheafOfModules.isFinitePresentation_of_isCoherent G
  have hfp : ((Scheme.Modules.pullback f).obj G).IsFinitePresentation :=
    @DCAG.SheafOfModules.modulePullback_isFinitePresentation _ _ f.toLRSHom.toShHom G hGfp
  exact DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFinitePresentation _ hfp

end AlgebraicGeometry

end
