/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Modules/FaithfullyFlatEffectiveDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Modules.EffectiveDescent
public import SchemeTheory.Descent.Modules.FaithfullyFlatEffective

/-!
# Faithfully flat descent for modules

## Main definitions

* `ModuleCat.DescentData.invariantsBaseChangeEquiv`: if `A` is faithfully flat over `R`, then the
  base change to `A` of the invariants of a descent datum is its module.

## References

* [Stacks Project, Tag 023N](https://stacks.math.columbia.edu/tag/023N)
-/

@[expose] public section

universe u w

open CategoryTheory TensorProduct

namespace ModuleCat

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Module.FaithfullyFlat R A]

/-- If `A` is faithfully flat over `R`, then the base change to `A` of the invariants of a descent
datum is its module. -/
@[stacks 023N "a descent datum is the base change of its invariants", sga "1 VIII 1.6"]
noncomputable def DescentData.invariantsBaseChangeEquiv
    (D : DescentData.{u, u, max u w} R A) :
    (A ⊗[R] invariantSubmodule R A D) ≃ₗ[A] D.module :=
  descentCounitLinearEquiv R A (Algebra.UniversallyInjective.of_faithfullyFlat R A) D

/-- The isomorphism `invariantsBaseChangeEquiv` sends `a ⊗ m` to `a • m`. -/
@[simp]
theorem DescentData.invariantsBaseChangeEquiv_tmul
    (D : DescentData.{u, u, max u w} R A) (a : A) (m : invariantSubmodule R A D) :
    DescentData.invariantsBaseChangeEquiv R A D (a ⊗ₜ[R] m) = a • (m.1 : D.module) :=
  descentCounitLinearEquiv_tmul R A _ D a m

end ModuleCat
