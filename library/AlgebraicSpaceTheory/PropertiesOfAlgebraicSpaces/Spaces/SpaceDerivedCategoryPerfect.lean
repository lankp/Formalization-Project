/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpaceDerivedCategoryPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SpaceDerivedCategory
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects

/-!
# Perfect objects of the derived category of an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.spaceIsPerfect`: the perfect objects of $D(\mathcal O_X)$.

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An object of $D(\mathcal O_X)$ is perfect if it is perfect on the small étale ringed site of
$X$. It is an abbreviation, so that the results on ringed sites apply. -/
abbrev spaceIsPerfect (X : AlgebraicSpaces B S hS) (E : spaceDerivedCategory B S hS X) : Prop :=
  letI := spaceHasDerivedCategory B S hS X
  (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E

end AlgebraicGeometry.Space
