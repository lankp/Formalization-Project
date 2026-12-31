/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SliceAssociatedModuleSheafCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.LocallyBijective
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSectionsComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import SchemeTheory.LimitsOfSchemes.AffineHom
public import SchemeTheory.LimitsOfSchemes.HomGlue
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import SchemeTheory.Descent.FpqcHomSheafRefinement

/-!
# The sheaf condition for the module `Mᵃ` on the slice at a chart

Let `X` be an étale chart of an algebraic space over `S` and let `M` be a quasi-coherent module on
the scheme of `X`.  The sections of the pullbacks of `M` form a sheaf on the slice of the small
étale site at `X`.  So the module `Mᵃ` of Stacks 03DU is defined for every such `M`.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.isSheaf_sliceAssociatedPresheaf_of_isQuasicoherent`: the
  sheaf condition.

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

/-- The presheaf `Mᵃ` of a quasi-coherent module `M` on the scheme of a chart is a sheaf on the
slice of the small étale site at the chart. -/
theorem isSheaf_sliceAssociatedPresheaf_of_isQuasicoherent (M : (chartScheme X).Modules)
    [M.IsQuasicoherent] :
    Presheaf.IsSheaf ((topology B S hS F).over X)
      (DCAG.Sites.associatedPresheaf (chartScheme X) M (sliceToOver B S hS F X)) :=
  DCAG.Sites.isSheaf_associatedPresheaf_of_isContinuous _ M _ _
    (quasiCoherentPresheaf_isSheaf_fpqc (chartScheme X) M)

end AlgebraicGeometry.Space.SmallEtale

end
