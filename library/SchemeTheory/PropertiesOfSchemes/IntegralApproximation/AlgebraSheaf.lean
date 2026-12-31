/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IntegralApproximation/AlgebraSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare

/-!
# Integral sheaves of algebras

## Main definitions

* `DCAG.RelativeSpec.AlgebraSheaf.IsIntegral`: `Γ(X, U) → A(U)` is integral for every affine open
  `U`

## Main results

* `DCAG.RelativeSpec.AlgebraSheaf.IsIntegral.finite_app_of_finiteType`: sections over an affine open
  that are integral and of finite type are finite.

## References

* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
* [Stacks Project, Tag 02JJ](https://stacks.math.columbia.edu/tag/02JJ)
-/

@[expose] public section

open AlgebraicGeometry Opposite

universe u

namespace DCAG.RelativeSpec.AlgebraSheaf

variable {X : Scheme.{u}}

/-- A sheaf of algebras is integral if its structure map is integral on the sections over every
affine open. -/
def IsIntegral (A : AlgebraSheaf X) : Prop :=
  ∀ U : X.Opens, IsAffineOpen U → RingHom.IsIntegral (A.hom.hom.app (op U)).hom

/-- If a sheaf of algebras is integral and its sections over an affine open `U` are of finite type
over `Γ(X, U)`, then they are finite ([Stacks, Tag 02JJ]). -/
theorem IsIntegral.finite_app_of_finiteType {A : AlgebraSheaf X} (hA : A.IsIntegral)
    {U : X.Opens} (hU : IsAffineOpen U)
    (h : RingHom.FiniteType (A.hom.hom.app (op U)).hom) :
    RingHom.Finite (A.hom.hom.app (op U)).hom :=
  (hA U hU).to_finite h

end DCAG.RelativeSpec.AlgebraSheaf
