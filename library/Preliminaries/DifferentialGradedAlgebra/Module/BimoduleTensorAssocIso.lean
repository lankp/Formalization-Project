/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorAssocIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorAssocInverse

/-!
# The tensor product with a bimodule is associative

Let `N` be a differential graded `(A, B)`-bimodule and `N'` a differential graded `(B, C)`-bimodule.
The homomorphisms between `M ⊗_A (N ⊗_B N')` and `(M ⊗_A N) ⊗_B N'` are mutually inverse and natural
in `M`, since they are so on pure tensors.

## Main definitions

* `DifferentialGraded.Bimodule.assocIso`: `M ⊗_A (N ⊗_B N') ≅ (M ⊗_A N) ⊗_B N'`
* `DifferentialGraded.Bimodule.tensorCompFunctorAssocIso`: the isomorphism of functors

## References

* [Stacks Project, Tag 09LM](https://stacks.math.columbia.edu/tag/09LM)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] {A B C : DifferentialGradedAlgebra.{u, u} R}

/-- Two morphisms out of `M ⊗_A (N ⊗_B N')` agreeing on every pure tensor `x ⊗ (y ⊗ y')` are
equal. -/
private theorem compTensor_hom_ext (N : Bimodule A B) (N' : Bimodule B C)
    (M : DifferentialGradedModule.{u, u, u} A) {P : DifferentialGradedModule.{u, u, u} C}
    (f g : tensorObj (compTensor N N') M ⟶ P)
    (h : ∀ (x : M.M) (y : N.rightModule.M) (y' : N'.rightModule.M),
      f.toFun ((tensorPure (compTensor N N') M).toLinearMap x
          ((tensorPure N' N.rightModule).toLinearMap y y')) =
        g.toFun ((tensorPure (compTensor N N') M).toLinearMap x
          ((tensorPure N' N.rightModule).toLinearMap y y'))) :
    f = g := by
  refine tensorObj_hom_ext (compTensor N N') M _ _ fun x z ↦ ?_
  exact LinearMap.congr_fun (tensorObj_linearMap_ext N' N.rightModule
    (f.toFun.comp (assocPure N N' M x)) (g.toFun.comp (assocPure N N' M x)) (h x)) z

/-- The composite `M ⊗_A N'' ⟶ (M ⊗_A N) ⊗_B N' ⟶ M ⊗_A N''` is the identity. -/
theorem assocForward_assocInverse (N : Bimodule A B) (N' : Bimodule B C)
    (M : DifferentialGradedModule.{u, u, u} A) :
    assocForward N N' M ≫ assocInverse N N' M = 𝟙 (tensorObj (compTensor N N') M) := by
  refine compTensor_hom_ext N N' M _ _ fun x y y' ↦ ?_
  change (assocInverse N N' M).toFun ((assocForward N N' M).toFun
      ((tensorPure (compTensor N N') M).toLinearMap x
        ((tensorPure N' N.rightModule).toLinearMap y y'))) =
    (tensorPure (compTensor N N') M).toLinearMap x
      ((tensorPure N' N.rightModule).toLinearMap y y')
  rw [assocForward_pure]
  exact assocInverse_pure ..

/-- The composite `(M ⊗_A N) ⊗_B N' ⟶ M ⊗_A N'' ⟶ (M ⊗_A N) ⊗_B N'` is the identity. -/
theorem assocInverse_assocForward (N : Bimodule A B) (N' : Bimodule B C)
    (M : DifferentialGradedModule.{u, u, u} A) :
    assocInverse N N' M ≫ assocForward N N' M = 𝟙 (tensorObj N' (tensorObj N M)) := by
  refine tensorObj_hom_ext N' (tensorObj N M) _ _ fun w y' ↦ ?_
  have key : ((assocInverse N N' M ≫ assocForward N N' M).toFun.comp
        ((tensorPure N' (tensorObj N M)).toLinearMap.flip y')) =
      (tensorPure N' (tensorObj N M)).toLinearMap.flip y' := by
    refine tensorObj_linearMap_ext N M _ _ fun x y ↦ ?_
    change (assocForward N N' M).toFun ((assocInverse N N' M).toFun
        ((tensorPure N' (tensorObj N M)).toLinearMap
          ((tensorPure N M).toLinearMap x y) y')) =
      (tensorPure N' (tensorObj N M)).toLinearMap ((tensorPure N M).toLinearMap x y) y'
    rw [assocInverse_pure]
    exact assocForward_pure N N' M x y y'
  exact LinearMap.congr_fun key w

/-- The isomorphism `M ⊗_A (N ⊗_B N') ≅ (M ⊗_A N) ⊗_B N'` of right differential graded `C`-modules,
`x ⊗ (y ⊗ y') ↦ (x ⊗ y) ⊗ y'`. -/
def assocIso (N : Bimodule A B) (N' : Bimodule B C)
    (M : DifferentialGradedModule.{u, u, u} A) :
    tensorObj (compTensor N N') M ≅ tensorObj N' (tensorObj N M) where
  hom := assocForward N N' M
  inv := assocInverse N N' M
  hom_inv_id := assocForward_assocInverse N N' M
  inv_hom_id := assocInverse_assocForward N N' M

/-- The associativity comparison is natural in the module. -/
theorem assocForward_naturality (N : Bimodule A B) (N' : Bimodule B C)
    {M M₂ : DifferentialGradedModule.{u, u, u} A} (f : M ⟶ M₂) :
    (tensorCompFunctor (compTensor N N')).map f ≫ assocForward N N' M₂ =
      assocForward N N' M ≫ (tensorCompFunctor N').map ((tensorCompFunctor N).map f) := by
  refine compTensor_hom_ext N N' M _ _ fun x y y' ↦ ?_
  change (assocForward N N' M₂).toFun
      (((tensorCompFunctor (compTensor N N')).map f).toFun
        ((tensorPure (compTensor N N') M).toLinearMap x
          ((tensorPure N' N.rightModule).toLinearMap y y'))) =
    ((tensorCompFunctor N').map ((tensorCompFunctor N).map f)).toFun
      ((assocForward N N' M).toFun
        ((tensorPure (compTensor N N') M).toLinearMap x
          ((tensorPure N' N.rightModule).toLinearMap y y')))
  rw [tensorCompFunctor_map_pure (compTensor N N') f x
      ((tensorPure N' N.rightModule).toLinearMap y y'),
    assocForward_pure N N' M₂ (f.toFun x) y y', assocForward_pure N N' M x y y']
  refine Eq.symm ((tensorCompFunctor_map_pure N' ((tensorCompFunctor N).map f)
    ((tensorPure N M).toLinearMap x y) y').trans ?_)
  exact congrArg (fun w ↦ (tensorPure N' (tensorObj N M₂)).toLinearMap w y')
    (tensorCompFunctor_map_pure N f x y)

/-- Tensoring with the composite bimodule `N ⊗_B N'` is tensoring with `N` followed by tensoring
with `N'`. -/
def tensorCompFunctorAssocIso (N : Bimodule A B) (N' : Bimodule B C) :
    tensorCompFunctor (compTensor N N') ≅ tensorCompFunctor N ⋙ tensorCompFunctor N' :=
  NatIso.ofComponents (fun M ↦ assocIso N N' M) fun f ↦ assocForward_naturality N N' f

end DifferentialGraded.Bimodule

end
