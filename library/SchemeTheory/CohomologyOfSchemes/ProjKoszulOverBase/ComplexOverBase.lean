/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjKoszulOverBase/ComplexOverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.CohomologyOfSchemes.ProjKoszulOverBase.Acyclic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.Twist

/-!
# The Koszul complex on projective space over a scheme

For a scheme `S` the Koszul complex on `ℙⁿ_S` is the inverse image of the one on `ℙⁿ_ℤ`.  It is
exact.

## Main definitions

* `koszulOver`: the Koszul complex on `ℙⁿ_S`.

## Main results

* `acyclic_koszulOver`: the exactness.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0BQS
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ProjKoszulOverBase

open DCAG.AlgebraicGeometry.ProjKoszulComplex
open DCAG.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

variable (n : ℕ) (S : Scheme.{u}) (a : ℤ)

/-- The projection `ℙⁿ_S ⟶ ℙⁿ_ℤ`. -/
abbrev toProj : projectiveSpaceOver n S ⟶ AlgebraicGeometry.Proj (polyGrading (ULift.{u} ℤ) n) :=
  projectiveSpaceOver.toIntegralAtUniverse n S

/-- The Koszul complex of the coordinates on `ℙⁿ_S`. -/
def koszulOver : CochainComplex (projectiveSpaceOver n S).Modules ℤ :=
  ((Scheme.Modules.pullback (toProj n S)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (koszulComplex (ULift.{u} ℤ) n a)

/-- The Koszul complex on `ℙⁿ_S` is exact. -/
theorem acyclic_koszulOver : (koszulOver n S a).Acyclic :=
  acyclic_pullback_koszulComplex (ULift.{u} ℤ) n (toProj n S) a

/-- The Koszul complex on `ℙⁿ_S` lies in the degrees `0, …, n + 1`. -/
theorem isZero_koszulOver_X (j : ℤ) (hj : j < 0 ∨ (n : ℤ) + 1 < j) :
    IsZero ((koszulOver n S a).X j) :=
  Functor.map_isZero _ (ExampleGenerator.isZero_koszulComplex_X (ULift.{u} ℤ) n a j hj)

end DCAG.AlgebraicGeometry.ProjKoszulOverBase
