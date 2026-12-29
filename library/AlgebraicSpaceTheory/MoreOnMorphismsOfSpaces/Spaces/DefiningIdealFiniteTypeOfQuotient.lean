/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DefiningIdealFiniteTypeOfQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CoherentKernel.Basic
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ConormalAlgebraDegreeZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteKernel
public import Preliminaries.Tags.StacksAttribute

/-!
# The ideal sheaf of a closed subspace whose structure-sheaf quotient is finitely presented

Let `X` be an algebraic space over a scheme `S` of a big fppf site and let `Z ⊆ X` be a closed
subspace with inclusion `i` and defining ideal sheaf `𝓘`.  Then `𝓘` is of finite type as soon as
the quotient `i_*𝒪_Z = 𝒪_X/𝓘` is of finite presentation: `𝓘` is the kernel in the short exact
sequence

`0 ⟶ 𝓘 ⟶ 𝒪_X ⟶ i_*𝒪_Z ⟶ 0`

of Stacks 09RP, the structure sheaf is of finite type, and Stacks 082T applies.

## Main results

* `AlgebraicGeometry.Space.isFiniteTypeOnSite_unit_structureRingSheaf`: the structure sheaf is of
  finite type on the small étale site.

## References

* [Stacks Project, Tag 082T](https://stacks.math.columbia.edu/tag/082T)
* [Stacks Project, Tag 09RP](https://stacks.math.columbia.edu/tag/09RP)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS) (Z : ClosedSubspaces B S hS X.1)

/-- **The structure sheaf of an algebraic space is of finite type on its small étale site.** -/
theorem isFiniteTypeOnSite_unit_structureRingSheaf :
    SheafOfModules.IsFiniteTypeOnSite
      (SheafOfModules.unit (structureRingSheaf B S hS X) : Modules.{u, u} B S hS X.1 X.2) :=
  DCAG.SheafOfModules.isFiniteTypeOnSite_of_isFiniteType
    (SheafOfModules.unit (structureRingSheaf B S hS X) : Modules.{u, u} B S hS X.1 X.2)
    inferInstance

end AlgebraicGeometry.Space

end
