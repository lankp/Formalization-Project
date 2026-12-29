/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SliceAssociatedModuleSheafCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange
public import Preliminaries.SitesAndSheaves.QuasiCompact
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSite
public import SchemeTheory.LimitsOfSchemes.AffineHom
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.FpqcOverSiteDichotomy

/-!
# The sheaf condition for the module `Mᵃ` on the slice at a chart

Let `F` be an algebraic space over a scheme `S` contained in a big fppf site `B` and let `X` be
an étale chart of `F`. For a quasi-coherent module `M` on the scheme of `X`, the presheaf of
pullback sections of `M` on the slice of the small étale site at `X` is a sheaf, so the module
`Mᵃ` of [Stacks, Tag 03DU], `AlgebraicGeometry.Space.SmallEtale.sliceAssociatedModule`, is
defined for every such `M`. This file records this and the two consequences for free modules
and for full faithfulness at an affine chart.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.isSheaf_sliceAssociatedPresheaf_of_isQuasicoherent`: the
  presheaf of pullback sections of a quasi-coherent module on the chart's scheme is a sheaf on
  the slice at the chart.

## References

* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 0GN7](https://stacks.math.columbia.edu/tag/0GN7)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space.SmallEtale

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (X : SmallEtale B S hS F)

/-- The presheaf of pullback sections of a quasi-coherent module `M` on the chart's scheme is a
sheaf on the slice of the small étale site at the chart. -/
theorem isSheaf_sliceAssociatedPresheaf_of_isQuasicoherent (M : (chartScheme X).Modules)
    [M.IsQuasicoherent] :
    Presheaf.IsSheaf ((topology B S hS F).over X)
      (DCAG.Sites.associatedPresheaf (chartScheme X) M (sliceToOver B S hS F X)) :=
  DCAG.Sites.isSheaf_associatedPresheaf_of_isContinuous _ M _ _
    (quasiCoherentPresheaf_isSheaf_fpqc' (chartScheme X) M)

end AlgebraicGeometry.Space.SmallEtale

end
