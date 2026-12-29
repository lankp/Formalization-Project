/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleCohomologyUniverseLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Finite.Basic
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStack
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerMultiplication
public import Preliminaries.SheavesOfModules.Ample.AmpleCriteria
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DimensionZeroOverField
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.NumericalIntersection
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Preliminaries.CohomologyOnSites.Modules.SectionUniverseLift

/-!
# Cohomology of an algebraic space in the universe of its structure sheaf

Let `X` be an algebraic space over `Spec A`, for a scheme in `Type u`. For an `𝒪_X`-module `M`
with sections in `Type u`, the universe of the structure sheaf, the cohomology over the base ring
(`AlgebraicGeometry.Space.cohomologyOverBase`) of its universe lift `M↑` is the universe lift of
the right derived functors of `DCAG.Cohomology.SiteModules.globalSectionsFunctor` at `M`:
`Hⁱ(X, M↑) ≅ Hⁱ(X, M)↑` as `A`-modules.

As an application, the additivity of the twisted Euler characteristics along a short exact
sequence of coherent modules on a proper algebraic space over a field (Stacks 0DN2 for the
twists) follows from the statements of Stacks 08AS and Stacks 072C in the universe of the
structure sheaf.

## Main results

* `AlgebraicGeometry.Space.hasSeparator_modules`: the `𝒪_X`-modules with sections in the
  universe of the structure sheaf have a separator.

## References

* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
* [Stacks Project, Tag 08AS](https://stacks.math.columbia.edu/tag/08AS)
* [Stacks Project, Tag 072C](https://stacks.math.columbia.edu/tag/072C)
* [Stacks Project, Tag 0DN2](https://stacks.math.columbia.edu/tag/0DN2)
-/

@[expose] public noncomputable section

open CategoryTheory Limits DCAG.Cohomology.SiteModules

universe u w

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

section Instances

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The `𝒪_F`-modules on the small étale ringed site of an algebraic space, at the universe of
the structure rings, have a separator. -/
alias hasSeparator_modules := hasSeparator_modules_ringUniverse

end Instances

end AlgebraicGeometry.Space
