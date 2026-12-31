/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorTriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; exactness is deduced from a
statement on all differential graded functors.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorShift
public import Preliminaries.DifferentialGradedAlgebra.Module.ExactFunctor
public import Preliminaries.Tags.StacksAttribute

/-!
# Tensoring with a bimodule is exact on homotopy categories

Let `N` be a differential graded `(A, B)`-bimodule.  The functor `M ↦ M ⊗_A N` from `K(A, d)` to
`K(B, d)` commutes with the shift and carries distinguished triangles to distinguished triangles.

## References

* [Stacks Project, Tag 09LR](https://stacks.math.columbia.edu/tag/09LR)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, u} R}

open DifferentialGradedModule

/-- The functor `M ↦ M ⊗_A N` on homotopy categories commutes with the shift. -/
instance tensorHomotopyFunctorCommShift (N : Bimodule A B) :
    (tensorHomotopyFunctor N).CommShift ℤ :=
  commShiftOfQuotientIso (tensorCompFunctor N) (tensorCompFunctorQuotientIso N)

/-- The isomorphism between the functors `M ↦ M ⊗_A N` on modules and on homotopy categories is
compatible with the shift. -/
instance tensorCompFunctorQuotientIso_commShift (N : Bimodule A B) :
    NatTrans.CommShift (tensorCompFunctorQuotientIso N).hom ℤ :=
  commShift_hom_of_quotientIso (tensorCompFunctor N) (tensorCompFunctorQuotientIso N)

/-- The functor `M ↦ M ⊗_A N` from `K(A, d)` to `K(B, d)` is exact. -/
@[stacks 09LR]
instance isTriangulated_tensorHomotopyFunctor (N : Bimodule A B) :
    (tensorHomotopyFunctor N).IsTriangulated :=
  isTriangulated_of_quotientIso (tensorCompFunctor N) (tensorCompFunctorQuotientIso N)
    fun {K _ M} _ _ c ↦ by
    refine ⟨c.map (tensorDGFunctor N).functor, tensorObj_hom_ext N M _ _ fun x y ↦ ?_⟩
    refine (LinearMap.congr_fun (connectingHom_map_toFun (tensorDGFunctor N).functor c) _).trans ?_
    refine ((tensorDGFunctor N).map_pure (connectingHom c).toHomogeneousMap x y).trans (Eq.symm ?_)
    exact (congrArg (tensorShiftIso N K 1).inv.toFun
      (tensorCompFunctor_map_pure N (connectingHom c) x y)).trans
        (tensorShiftIso_inv_pure N K 1 _ y)

end DifferentialGraded.Bimodule
