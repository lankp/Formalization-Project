/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveAffineOrHProjective/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceProper
public import SchemeTheory.LimitsOfSchemes.AffineBaseCohomology
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericBaseChange
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.Varieties.AmpleCurve.Basic

/-!
# The local rings of a scheme of dimension at most one

The dimension of a scheme is the supremum of the Krull dimensions of its local rings. Hence the
local rings of a scheme of dimension at most one have Krull dimension at most one.

## Main results

* `AlgebraicGeometry.krullDimLE_one_stalk_of_topologicalKrullDim_le_one`: the bound for the local
  rings.

## References

* [Stacks Project, Tag 04MU](https://stacks.math.columbia.edu/tag/04MU)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The local rings of a scheme of dimension at most one have Krull dimension at most one; see
[Stacks, Tag 04MU]. -/
theorem krullDimLE_one_stalk_of_topologicalKrullDim_le_one (X : Scheme.{u})
    (hX : topologicalKrullDim X ≤ 1) (x : X) : Ring.KrullDimLE 1 (X.presheaf.stalk x) :=
  Ring.krullDimLE_iff.mpr <| le_trans
    (le_iSup (fun y : X ↦ ringKrullDim (X.presheaf.stalk y)) x)
    (by rw [← topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]; exact hX)

end AlgebraicGeometry
