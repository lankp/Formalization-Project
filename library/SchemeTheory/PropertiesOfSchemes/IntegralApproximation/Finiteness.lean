/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IntegralApproximation/Finiteness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebra.Basic
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.AlgebraSheaf

/-!
# Finite sheaves of algebras

## Main definitions

* `DCAG.RelativeSpec.AlgebraSheaf.IsFinite`: `Γ(X, U) → A(U)` is finite for every affine open `U`

## Main results

* `DCAG.RelativeSpec.AlgebraSheaf.IsFinite.isFiniteType`
* `DCAG.RelativeSpec.AlgebraSheaf.IsIntegral.isFinite_of_isFiniteType`: integral and of finite type
  is finite.

## References

* [Stacks Project, Tag 086N](https://stacks.math.columbia.edu/tag/086N)
* [Stacks Project, Tag 02JJ](https://stacks.math.columbia.edu/tag/02JJ)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace DCAG.RelativeSpec.AlgebraSheaf

variable {X : Scheme.{u}}

/-- A sheaf of algebras is finite if its structure map is finite on the sections over every affine
open. -/
def IsFinite (A : AlgebraSheaf X) : Prop :=
  ∀ U : X.Opens, IsAffineOpen U → RingHom.Finite (A.hom.hom.app (op U)).hom

/-- A finite sheaf of algebras is of finite type. -/
theorem IsFinite.isFiniteType {A : AlgebraSheaf X} (hA : A.IsFinite) : A.IsFiniteType :=
  fun U hU ↦ (hA U hU).to_finiteType

/-- An integral sheaf of algebras of finite type is finite ([Stacks, Tag 02JJ]). -/
@[ega "II 6.1.2" "partial"]
theorem IsIntegral.isFinite_of_isFiniteType {A : AlgebraSheaf X} (hA : A.IsIntegral)
    (h : A.IsFiniteType) : A.IsFinite :=
  fun U hU ↦ hA.finite_app_of_finiteType hU (h U hU)

end DCAG.RelativeSpec.AlgebraSheaf
