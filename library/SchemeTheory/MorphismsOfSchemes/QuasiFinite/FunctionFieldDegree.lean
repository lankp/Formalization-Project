/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/FunctionFieldDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Tactic
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ConstructionsOfSchemes.FunctionField.DominantMap
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula

/-!
# The degree of a dominant morphism of integral schemes

## Main definitions

* `AlgebraicGeometry.degreeOver`: the degree `deg(X/Y) = [R(X) : R(Y)]` of a dominant morphism `X ⟶
  Y` locally of finite type of integral schemes.

## Main results

* `AlgebraicGeometry.degreeOver_eq_finrank`: the degree for a given algebra structure.

## References

* [Stacks Project, Tag 02NY](https://stacks.math.columbia.edu/tag/02NY)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

section Degree

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Stacks 02NY.** The *degree of `X` over `Y`*, for a dominant morphism `f : X ⟶ Y` locally of
finite type of integral schemes: the degree `[R(X) : R(Y)]` of the extension of function fields. It
is `0` if the extension is infinite. -/
@[stacks 02NY]
noncomputable def degreeOver (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [LocallyOfFiniteType f] [IsDominant f] : ℕ :=
  letI := (dominantFunctionFieldMap f).toAlgebra
  Module.finrank Y.functionField X.functionField

variable [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType f] [IsDominant f]

/-- The degree of `X` over `Y` is the dimension of `R(X)` over `R(Y)` for every algebra structure
whose structure map is the one induced by `f`. -/
theorem degreeOver_eq_finrank [Algebra Y.functionField X.functionField]
    (hf : algebraMap Y.functionField X.functionField = dominantFunctionFieldMap f) :
    degreeOver f = Module.finrank Y.functionField X.functionField := by
  unfold degreeOver
  congr 1
  exact congrArg (fun i ↦ @Algebra.toModule _ _ _ _ i)
    (Algebra.algebra_ext _ _ fun r ↦ by rw [hf]; rfl)

end Degree

end AlgebraicGeometry

end
