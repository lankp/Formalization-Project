/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/AbsoluteTensorModuleLeftFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.AbsoluteTensorModule

/-!
# The tensor product over the base ring as a functor of the left factor

For a right differential graded `B`-module `N`, the right differential graded `B`-module `L ⊗_R N`
is a functor of the right differential graded `A`-module `L`.

## Main definitions

* `DifferentialGradedModule.absModLeftMap`: the homomorphism `φ ⊗ 1`
* `DifferentialGradedModule.absoluteTensorLeftFunctor`: the functor `- ⊗_R N`

## References

* [Stacks Project, Tag 09JI](https://stacks.math.columbia.edu/tag/09JI)
* [Stacks Project, Tag 065W](https://stacks.math.columbia.edu/tag/065W)
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct DirectSum

universe u

namespace DifferentialGradedModule

attribute [local instance] absModRightModule absModRightScalarTower absModDecomposition

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, u} R}

/-- The homomorphism `φ ⊗ 1 : L ⊗_R N ⟶ L' ⊗_R N` of a homomorphism `φ : L ⟶ L'`. -/
def absModLeftMap {L L' : DifferentialGradedModule.{u, u, u} A} (φ : L ⟶ L')
    (N : DifferentialGradedModule.{u, u, u} B) :
    absoluteTensorModule L N ⟶ absoluteTensorModule L' N where
  toFun := TensorProduct.map φ.toFun LinearMap.id
  map_smul z b := by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => simp only [smul_add, map_add, hu, hv]
    | tmul u v =>
      rw [absMod_smul_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.id_apply, absMod_smul_tmul]
  map_grading n z hz := by
    suffices h : absModGrading L N n ≤ (absModGrading L' N n).comap
        (TensorProduct.map φ.toFun LinearMap.id) from h hz
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, q, u, v, hu, hv, rfl, rfl⟩
    exact absModTmul_mem L' N p q _ _ (φ.map_grading p u hu) hv
  map_d := by
    refine TensorProduct.ext' fun x y ↦ ?_
    change TensorProduct.map φ.toFun LinearMap.id (absModDifferential L N (x ⊗ₜ[R] y)) =
      absModDifferential L' N (φ.toFun x ⊗ₜ[R] y)
    induction x using DirectSum.Decomposition.inductionOn L.grading with
    | zero => simp
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | @homogeneous p x =>
      rw [absModDifferential_tmul, map_add, map_zsmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, φ.toFun_d_apply]
      exact (absModDifferential_tmul L' N p ⟨_, φ.map_grading p x x.2⟩ y).symm

/-- The map `φ ⊗ 1` sends a pure tensor `x ⊗ y` to `φ x ⊗ y`. -/
@[simp]
theorem absModLeftMap_tmul {L L' : DifferentialGradedModule.{u, u, u} A} (φ : L ⟶ L')
    (N : DifferentialGradedModule.{u, u, u} B) (x : L.M) (y : N.M) :
    (absModLeftMap φ N).toFun (x ⊗ₜ[R] y) = φ.toFun x ⊗ₜ[R] y := by
  rw [show (absModLeftMap φ N).toFun = TensorProduct.map φ.toFun LinearMap.id from rfl,
    TensorProduct.map_tmul, LinearMap.id_apply]

/-- Two homomorphisms out of `L ⊗_R N` agree if they agree on pure tensors. -/
private theorem absoluteTensorModule_hom_ext {L : DifferentialGradedModule.{u, u, u} A}
    {N M : DifferentialGradedModule.{u, u, u} B} {f g : absoluteTensorModule L N ⟶ M}
    (h : ∀ (x : L.M) (y : N.M), f.toFun (x ⊗ₜ[R] y) = g.toFun (x ⊗ₜ[R] y)) : f = g :=
  DifferentialGradedModule.Hom.ext (TensorProduct.ext' h)

/-- The identity of `L` induces the identity of `L ⊗_R N`. -/
theorem absModLeftMap_id (L : DifferentialGradedModule.{u, u, u} A)
    (N : DifferentialGradedModule.{u, u, u} B) :
    absModLeftMap (𝟙 L) N = 𝟙 (absoluteTensorModule L N) :=
  absoluteTensorModule_hom_ext fun _ _ ↦ rfl

/-- The map induced by a composite is the composite of the induced maps:
`(φ ≫ ψ) ⊗ 1 = (φ ⊗ 1) ≫ (ψ ⊗ 1)`. -/
theorem absModLeftMap_comp {L L' L'' : DifferentialGradedModule.{u, u, u} A} (φ : L ⟶ L')
    (ψ : L' ⟶ L'') (N : DifferentialGradedModule.{u, u, u} B) :
    absModLeftMap (φ ≫ ψ) N = absModLeftMap φ N ≫ absModLeftMap ψ N :=
  absoluteTensorModule_hom_ext fun _ _ ↦ rfl

/-- The functor `L ↦ L ⊗_R N` from right differential graded `A`-modules to right differential
graded `B`-modules. -/
def absoluteTensorLeftFunctor (N : DifferentialGradedModule.{u, u, u} B) :
    DifferentialGradedModule.{u, u, u} A ⥤ DifferentialGradedModule.{u, u, u} B where
  obj L := absoluteTensorModule L N
  map φ := absModLeftMap φ N
  map_id L := absModLeftMap_id L N
  map_comp φ ψ := absModLeftMap_comp φ ψ N

/-- The functor `absoluteTensorLeftFunctor N` sends `L` to `L ⊗_R N`. -/
@[simp]
theorem absoluteTensorLeftFunctor_obj (N : DifferentialGradedModule.{u, u, u} B)
    (L : DifferentialGradedModule.{u, u, u} A) :
    (absoluteTensorLeftFunctor (A := A) N).obj L = absoluteTensorModule L N := rfl

/-- The functor `absoluteTensorLeftFunctor N` sends a homomorphism `φ` to `φ ⊗ 1`. -/
@[simp]
theorem absoluteTensorLeftFunctor_map {L L' : DifferentialGradedModule.{u, u, u} A} (φ : L ⟶ L')
    (N : DifferentialGradedModule.{u, u, u} B) :
    (absoluteTensorLeftFunctor N).map φ = absModLeftMap φ N := rfl

end DifferentialGradedModule

end
