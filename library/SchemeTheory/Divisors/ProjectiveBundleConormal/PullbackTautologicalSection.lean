/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleConormal/PullbackTautologicalSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictSheafTensorAgree
public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorMonoidal
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.ProjectiveBundleConormal.CanonicalMap
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.UnitSection
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.TautologicalMap
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjDegreeOne.Epi
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison
public import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism

/-!
# The pullback of a section to the inverse image of its open

The pullback of a section over `U` to `f ⁻¹ᵁ U` is its image under the unit of the adjunction
between pullback and direct image.

## Main results

* `DCAG.ProjectiveBundleConormal.pullbackSection_preimage_self`

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open DCAG.AlgebraicGeometry.RelativeProjDegreeOne (unitSection)

universe u

namespace DCAG.ProjectiveBundleConormal

/-- The pullback of a section over `U` to `f ⁻¹ᵁ U` is its image under the unit of the adjunction.
-/
theorem pullbackSection_preimage_self {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (h : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ U) (a : M.val.obj (op U)) :
    Scheme.Modules.pullbackSection f M U (f ⁻¹ᵁ U) h a = unitSection f M U a :=
  (congrArg (fun k ↦ ((Scheme.Modules.pullback f).obj M).val.map k (unitSection f M U a))
    (Subsingleton.elim (homOfLE h).op (𝟙 (op (f ⁻¹ᵁ U))))).trans
    (PresheafOfModules.map_id_apply _ _ _)

end DCAG.ProjectiveBundleConormal

end
