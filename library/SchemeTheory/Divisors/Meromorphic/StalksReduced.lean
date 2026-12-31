/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/StalksReduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient

/-!
# Meromorphic functions on an affine open

## Main results

* `AlgebraicGeometry.IsAffineOpen.isLocalization_totalQuotientPresheaf_obj`: the presheaf of
  meromorphic functions has on an affine open the localization at the nonzerodivisors.

## References

* [Stacks Project, Tag 02OW](https://stacks.math.columbia.edu/tag/02OW)
* [Stacks Project, Tag 0EMF](https://stacks.math.columbia.edu/tag/0EMF)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- On an affine open, the sections of the presheaf of meromorphic functions are the total quotient
ring of the ring of regular functions. -/
theorem IsAffineOpen.isLocalization_totalQuotientPresheaf_obj
    {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    letI : Algebra Γ(X, U)
        ((X.presheaf.totalQuotientPresheaf).obj (Opposite.op U)) :=
      (X.presheaf.toTotalQuotientPresheaf.app (Opposite.op U)).hom.toAlgebra
    IsLocalization (nonZeroDivisors Γ(X, U))
      ((X.presheaf.totalQuotientPresheaf).obj (Opposite.op U)) := by
  let S := X.presheaf.submonoidPresheafOfStalk
    (fun x ↦ nonZeroDivisors (X.presheaf.stalk x))
  let Astd : Algebra Γ(X, U) (S.localizationPresheaf.obj (Opposite.op U)) := inferInstance
  have hAlg : (X.presheaf.toTotalQuotientPresheaf.app (Opposite.op U)).hom.toAlgebra = Astd :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  rw [← submonoidPresheafOfStalk_obj_eq_nonZeroDivisors X U hU]
  exact hAlg.symm ▸ (inferInstance : @IsLocalization (Γ(X, U)) _
    (S.obj (Opposite.op U)) (S.localizationPresheaf.obj (Opposite.op U)) _ Astd)

end AlgebraicGeometry
