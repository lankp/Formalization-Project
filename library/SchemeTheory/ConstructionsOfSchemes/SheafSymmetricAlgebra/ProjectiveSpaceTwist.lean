/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/ProjectiveSpaceTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.ProjectiveSpaceMorphism

/-!
# The projections of a projective bundle and of projective space to `ℙⁿ_ℤ`

The isomorphism `ℙ(𝒪_X^{n+1}) ≅ ℙⁿ_X` [Stacks, Tag 01OE] is compatible with the morphisms to `ℙⁿ_ℤ`
defined by the homogeneous coordinates.

## Main results

* `projectiveBundleIsoProjectiveSpace_hom_comp_toIntegralAtUniverse`: the isomorphism `ℙ(𝒪_X^{n+1})
  ≅ ℙⁿ_X` followed by the projection to `ℙⁿ_ℤ` is the morphism defined by the homogeneous
  coordinates.

## References

* [Stacks Project, Tag 01OE](https://stacks.math.columbia.edu/tag/01OE)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01VM](https://stacks.math.columbia.edu/tag/01VM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.SymGraded

variable {X : Scheme.{u}} (n : ℕ)

/-- The isomorphism `ℙ(𝒪_X^{n+1}) ≅ ℙⁿ_X` followed by the projection to `ℙⁿ_ℤ` is the morphism
defined by the homogeneous coordinates. -/
theorem projectiveBundleIsoProjectiveSpace_hom_comp_toIntegralAtUniverse :
    (projectiveBundleIsoProjectiveSpace (X := X) n).hom ≫
        AlgebraicGeometry.projectiveSpaceOver.toIntegralAtUniverse n X =
      projectiveBundleToIntegralModel n :=
  projectiveBundleToProjectiveSpace_snd n

end DCAG.SymGraded

end
