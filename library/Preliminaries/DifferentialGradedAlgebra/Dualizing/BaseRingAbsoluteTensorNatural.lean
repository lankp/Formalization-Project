/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseRingAbsoluteTensorNatural.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Dualizing.BaseRingAbsoluteTensor
public import Preliminaries.DifferentialGradedAlgebra.Module.AbsoluteTensorModuleLeftFunctor

/-!
# Naturality of the tensor product over the base ring in degree zero

For a differential graded `(R, B)`-bimodule `M`, the isomorphism `Dualizing.baseAbsBalanceIso`
between the tensor product of `K` with the bimodule `M` and the tensor product over `R` of the
complexes is natural in `K`.

## Main definitions

* `Dualizing.baseAbsBalanceNatIso`: the natural isomorphism

## References

* [Stacks Project, Tag 09LM](https://stacks.math.columbia.edu/tag/09LM)
-/

@[expose] public noncomputable section

open CategoryTheory DifferentialGraded DifferentialGradedModule
open scoped TensorProduct DirectSum

universe u

namespace Dualizing

attribute [local instance] DifferentialGradedModule.absModRightModule
  DifferentialGradedModule.absModRightScalarTower
  DifferentialGradedModule.absModDecomposition

variable {R : Type u} [CommRing R] (B : DifferentialGradedAlgebra.{u, u} R)

/-- The homomorphism `baseAbsForward` is natural in `K`. -/
theorem baseAbsForward_naturality (M : Bimodule (baseAlgebra R) B)
    {K K' : DifferentialGradedModule.{u, u, u} (baseAlgebra R)} (φ : K ⟶ K') :
    (Bimodule.tensorCompFunctor M).map φ ≫ baseAbsForward B K' M =
      baseAbsForward B K M ≫ absModLeftMap φ M.rightModule := by
  refine Bimodule.tensorObj_hom_ext M K _ _ fun x y ↦ ?_
  have hleft : ((Bimodule.tensorCompFunctor M).map φ).toFun
      ((Bimodule.tensorPure M K).toLinearMap x y) =
      (Bimodule.tensorPure M K').toLinearMap (φ.toFun x) y :=
    Bimodule.tensorCompFunctor_map_pure M φ x y
  have hK' : (baseAbsForward B K' M).toFun
      ((Bimodule.tensorPure M K').toLinearMap (φ.toFun x) y) =
      (φ.toFun x ⊗ₜ[R] y : K'.M ⊗[R] M.rightModule.M) :=
    baseAbsForward_pure B K' M (φ.toFun x) y
  have hK : (baseAbsForward B K M).toFun ((Bimodule.tensorPure M K).toLinearMap x y) =
      (x ⊗ₜ[R] y : K.M ⊗[R] M.rightModule.M) :=
    baseAbsForward_pure B K M x y
  change (baseAbsForward B K' M).toFun
      (((Bimodule.tensorCompFunctor M).map φ).toFun
        ((Bimodule.tensorPure M K).toLinearMap x y)) =
    (absModLeftMap φ M.rightModule).toFun
      ((baseAbsForward B K M).toFun ((Bimodule.tensorPure M K).toLinearMap x y))
  rw [hleft, hK', hK, absModLeftMap_tmul]

/-- The tensor product with the `(R, B)`-bimodule `M` is the tensor product over `R` with the
underlying complex of `M`, as functors on differential graded modules over `R` in degree zero. -/
def baseAbsBalanceNatIso (M : Bimodule (baseAlgebra R) B) :
    Bimodule.tensorCompFunctor M ≅
      absoluteTensorLeftFunctor (A := baseAlgebra R) M.rightModule :=
  NatIso.ofComponents (fun K ↦ baseAbsBalanceIso B K M)
    (fun φ ↦ baseAbsForward_naturality B M φ)

/-- The natural isomorphism `baseAbsBalanceNatIso` at `K` is `baseAbsForward`. -/
@[simp]
theorem baseAbsBalanceNatIso_hom_app (M : Bimodule (baseAlgebra R) B)
    (K : DifferentialGradedModule.{u, u, u} (baseAlgebra R)) :
    (baseAbsBalanceNatIso B M).hom.app K = baseAbsForward B K M := rfl

/-- The inverse of `baseAbsBalanceNatIso` at `K` is `baseAbsInverse`. -/
@[simp]
theorem baseAbsBalanceNatIso_inv_app (M : Bimodule (baseAlgebra R) B)
    (K : DifferentialGradedModule.{u, u, u} (baseAlgebra R)) :
    (baseAbsBalanceNatIso B M).inv.app K = baseAbsInverse B K M := rfl

end Dualizing

end
