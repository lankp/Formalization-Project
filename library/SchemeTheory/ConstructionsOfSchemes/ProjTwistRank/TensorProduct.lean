/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistRank/ExteriorPowerSum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerDegreeOne
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoproduct
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerProdSheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorProductRightExact
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafUnitSections
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjKoszulComplex.LocallyFree
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistRank.Basic

/-!
# The tensor product of two twists on projective space

## Main definitions

* `DCAG.AlgebraicGeometry.ProjTwistRank.tensorTwistingSheafIso`: the isomorphism of `𝒪(a) ⊗ 𝒪(b)`
  with `𝒪(a + b)` on the projective space over a ring.

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 01MT](https://stacks.math.columbia.edu/tag/01MT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.AlgebraicGeometry.ProjTwistRank

open DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.AlgebraicGeometry.ProjTrivialization
open AlgebraicGeometry.ProjectiveSpectrum.Proj

section Twists

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The isomorphism of `𝒪(a) ⊗ 𝒪(b)` with `𝒪(a + b)` on the projective space over `R` given by the
multiplication. -/
def tensorTwistingSheafIso (a b : ℤ) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor ((_root_.AlgebraicGeometry.Proj (polyGrading R
      n)).sheaf)).obj (twistingSheaf (polyGrading R n) a)).obj (twistingSheaf (polyGrading R n) b) ≅
      twistingSheaf (polyGrading R n) (a + b) :=
  ProjTwistDegreeOneCover.twistMultiplicationIso _ (degreeOneCover_polyGrading R n) a b

end Twists

end DCAG.AlgebraicGeometry.ProjTwistRank

end
