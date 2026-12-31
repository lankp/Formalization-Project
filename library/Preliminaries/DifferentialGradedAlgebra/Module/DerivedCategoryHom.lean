/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Preliminaries.DifferentialGradedAlgebra.Module.QuasiIsomorphism

/-!
# Morphisms in the derived category of a differential graded algebra

The functor `Q : K(A, d) ⥤ D(A, d)` is bijective on morphisms from `X` to `Y` if `X` has no
morphisms to acyclic modules, or if `Y` has no morphisms from acyclic modules.

## Main results

* `DifferentialGradedModule.bijective_q_map_of_leftOrthogonal`: the condition on `X`.
* `DifferentialGradedModule.bijective_q_map_of_rightOrthogonal`: the condition on `Y`.

## References

* [Stacks Project, Tag 09KY](https://stacks.math.columbia.edu/tag/09KY)
-/

public section

open CategoryTheory

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra.{u, v} R)

/-- The derived category `D(A, d)` is the quotient of `K(A, d)` by the acyclic modules. -/
instance isLocalization_q_acyclic_trW :
    (quasiIsomorphisms.{u, v, w} A).Q.IsLocalization (acyclic A).trW := by
  rw [acyclic_trW_eq_quasiIsomorphisms]
  infer_instance

variable {A}

/-- If `Hom_{K(A, d)}(X, N) = 0` for all acyclic `N`, then
`Hom_{D(A, d)}(X, Y) = Hom_{K(A, d)}(X, Y)` for all `Y`. -/
theorem bijective_q_map_of_leftOrthogonal {X : HomotopyCategory.{u, v, w} A}
    (hX : (acyclic A).leftOrthogonal X) (Y : HomotopyCategory A) :
    Function.Bijective ((quasiIsomorphisms A).Q.map : (X ⟶ Y) → _) :=
  hX.map_bijective_of_isTriangulated _ Y

/-- If `Hom_{K(A, d)}(N, Y) = 0` for all acyclic `N`, then
`Hom_{D(A, d)}(X, Y) = Hom_{K(A, d)}(X, Y)` for all `X`. -/
theorem bijective_q_map_of_rightOrthogonal {Y : HomotopyCategory.{u, v, w} A}
    (hY : (acyclic A).rightOrthogonal Y) (X : HomotopyCategory A) :
    Function.Bijective ((quasiIsomorphisms A).Q.map : (X ⟶ Y) → _) :=
  hY.map_bijective_of_isTriangulated _ X

/-- A quasi-isomorphism becomes an isomorphism in the derived category. -/
theorem isIso_q_map_toHomotopyCategory_map {M N : DifferentialGradedModule.{u, v, w} A} (f : M ⟶ N)
    (hf : QuasiIso ((forgetToCochainComplex A).map f)) :
    IsIso ((quasiIsomorphisms A).Q.map ((toHomotopyCategory A).map f)) :=
  Localization.inverts (quasiIsomorphisms A).Q (quasiIsomorphisms A) _
    ((quasiIsomorphisms_map_iff A f).2 hf)

end DifferentialGradedModule
