/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/QuotientGradedMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerInvertible
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.ConstructionsOfSchemes.GoodOpenClose.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.SymmetricToLaurentEpi
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A scheme with an invertible sheaf as a situation for the total space

## Main definitions

* `DCAG.RelativeProj.invertibleSituation`: a scheme `X` with an invertible sheaf, with the identity
  as the morphism to the base. The symmetric algebra and the algebra of all tensor powers of the
  sheaf do not depend on this morphism.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules (symmetricAlgebra symmetricAlgebraGen)
open SheafOfModules.GradedAlgebra (UnitalHom)

universe u

namespace DCAG.RelativeProj

variable {X : Scheme.{u}} (L : X.Modules)
  [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

/-- A scheme with an invertible sheaf as a line bundle over the scheme itself. -/
def invertibleSituation : DCAG.LineBundle.Situation.{u} where
  X := X
  S := X
  f := 𝟙 X
  L := L

/-- The scheme of `invertibleSituation L` is `X`. -/
@[simp]
theorem invertibleSituation_X : (invertibleSituation L).X = X := rfl

/-- The invertible sheaf of `invertibleSituation L` is `L`. -/
@[simp]
theorem invertibleSituation_L : (invertibleSituation L).L = L := rfl

end DCAG.RelativeProj

end
