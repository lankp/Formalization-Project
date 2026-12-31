/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistRank/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.ModulesOnSites.Sheaf.RingPresheaf
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.ModulesOnSites.Sheaf.TensorProductRightExact
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFunctorial
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPresentationExact
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.Basic
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjTwistQuotient.Basic
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import SchemeTheory.ConstructionsOfSchemes.ProjTrivialization.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistDegreeOneCover.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Basic
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.PropertiesOfSchemes.ProjPolyChart.Cover
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# The standard cover of projective space

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading`: the projective space over a
  ring is covered by the opens `D₊(Tᵢ)`, which belong to elements of degree one. Hence the sheaves
  `𝒪(d)` are invertible.

## References

* [Stacks Project, Tag 01MT](https://stacks.math.columbia.edu/tag/01MT)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.AlgebraicGeometry.ProjTwistRank

open DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.AlgebraicGeometry.ProjTrivialization

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The projective space over `R` is covered by opens `D₊(f)` with `f` of degree one. -/
theorem degreeOneCover_polyGrading :
    DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.DegreeOneCover (polyGrading R n) := by
  refine top_le_iff.1 ?_
  rw [← iSup_basicOpen_X_eq_top R n]
  exact iSup_le fun i ↦ le_iSup_of_le ⟨MvPolynomial.X i, X_mem_one R n i⟩ le_rfl

end DCAG.AlgebraicGeometry.ProjTwistRank

end
