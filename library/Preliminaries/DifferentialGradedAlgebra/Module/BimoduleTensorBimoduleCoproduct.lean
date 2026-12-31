/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorBimoduleCoproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; shortened; one induction principle
for direct sums
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorBimoduleVariable
public import Preliminaries.DifferentialGradedAlgebra.Module.DirectSum

/-!
# The tensor product with a direct sum of bimodules

Let `W` be a right differential graded `B`-module.  The functor `W ⊗_B -` on differential graded
`(B, C)`-bimodules, as right differential graded modules over `Bᵒᵖ ⊗_R C`, preserves direct sums.

## Main results

* `DifferentialGraded.Bimodule.preservesColimit_tensorBimoduleFunctor`.

## References

* [Stacks Project, Tag 09LM](https://stacks.math.columbia.edu/tag/09LM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] (B C : DifferentialGradedAlgebra.{u, u} R)
  (W : DifferentialGradedModule.{u, u, u} B) {ι : Type u} [DecidableEq ι]
  (Y : ι → DifferentialGradedModule.{u, u, u} (tensorAlgebra B C))
  {T : DifferentialGradedModule.{u, u, u} C} (g : ∀ i, tensorObj (ofTensorModule B C (Y i)) W ⟶ T)

/-- The bilinear map `(x, y) ↦ ∑ᵢ gᵢ(x ⊗ yᵢ)` given by homomorphisms `gᵢ : W ⊗_B Yᵢ ⟶ T`. -/
def directSumBilinear : W.M →ₗ[R] (directSumObj Y).M →ₗ[R] T.M :=
  (DirectSum.toModule R ι (W.M →ₗ[R] T.M) fun i ↦
    ((tensorPure (ofTensorModule B C (Y i)) W).toLinearMap.compr₂ (g i).toFun).flip).flip

/-- The value of `directSumBilinear` on an element of a summand. -/
theorem directSumBilinear_directSumInj (x : W.M) (j : ι) (z : (Y j).M) :
    directSumBilinear B C W Y g x ((directSumInj Y j).toFun z) =
      (g j).toFun ((tensorPure (ofTensorModule B C (Y j)) W).toLinearMap x z) :=
  congrArg (fun f : W.M →ₗ[R] T.M ↦ f x) (DirectSum.toModule_lof (R := R)
    (φ := fun i ↦ ((tensorPure (ofTensorModule B C (Y i)) W).toLinearMap.compr₂ (g i).toFun).flip) j
      z)

private theorem d_directSumBilinear (p : ℤ) (x : W.grading p) (y : (directSumObj Y).M) :
    T.d (directSumBilinear B C W Y g x y) = directSumBilinear B C W Y g (W.d x) y +
      (p.negOnePow : ℤ) • directSumBilinear B C W Y g x ((directSumObj Y).d y) := by
  refine LinearMap.congr_fun (f := T.d ∘ₗ directSumBilinear B C W Y g x)
    (g := directSumBilinear B C W Y g (W.d x) +
      (p.negOnePow : ℤ) • (directSumBilinear B C W Y g x ∘ₗ (directSumObj Y).d))
    (DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun z ↦ ?_) y
  change T.d (directSumBilinear B C W Y g x ((directSumInj Y j).toFun z)) =
    directSumBilinear B C W Y g (W.d x) ((directSumInj Y j).toFun z) +
      (p.negOnePow : ℤ) • directSumBilinear B C W Y g x
        ((directSumObj Y).d ((directSumInj Y j).toFun z))
  rw [← Hom.toFun_d_apply, directSumBilinear_directSumInj, directSumBilinear_directSumInj,
    directSumBilinear_directSumInj,
    ← map_zsmul, ← map_add, ← Hom.toFun_d_apply]
  exact congrArg (g j).toFun ((tensorPure (ofTensorModule B C (Y j)) W).map_d p x z)

private theorem directSumBilinear_op_smul_right (x : W.M)
    (y : (ofTensorModule B C (directSumObj Y)).rightModule.M) (c : C.A) :
    directSumBilinear B C W Y g x (MulOpposite.op c • y) =
      MulOpposite.op c • directSumBilinear B C W Y g x y := by
  refine directSumObj_induction Y (p :=
    fun y : (ofTensorModule B C (directSumObj Y)).rightModule.M ↦
    directSumBilinear B C W Y g x (MulOpposite.op c • y) =
    MulOpposite.op c • directSumBilinear B C W Y g x y) y ?_ (fun j z ↦ ?_) fun y₁ y₂ h₁ h₂ ↦ ?_
  · exact (congrArg _ (smul_zero _)).trans ((map_zero _).trans
      ((congrArg _ (map_zero _)).trans (smul_zero _)).symm)
  · exact (congrArg _ ((ofTensorHom B C (directSumInj Y j)).rightHom.map_smul z c).symm).trans
      ((directSumBilinear_directSumInj B C W Y g x j _).trans
        ((congrArg (g j).toFun ((tensorPure (ofTensorModule B C (Y j)) W).map_right x z c)).trans
          (((g j).map_smul _ c).trans
            (congrArg _ (directSumBilinear_directSumInj B C W Y g x j z).symm))))
  · exact (congrArg _ (smul_add _ _ _)).trans
      ((map_add _ _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans
      ((congrArg _ (map_add _ y₁ y₂)).trans (smul_add _ _ _)).symm))

/-- The bilinear map `directSumBilinear` is balanced. -/
def directSumBalanced : BalancedBilinearMap W (ofTensorModule B C (directSumObj Y)) T where
  toLinearMap := directSumBilinear B C W Y g
  map_grading p q x y := by
    refine directSumObj_induction_of_mem (p := fun y ↦ directSumBilinear B C W Y g x y ∈
      T.grading (p + q)) Y y.2
      ?_ (fun j z hz ↦ ?_) fun y₁ y₂ h₁ h₂ ↦ ?_
    · exact (map_zero (directSumBilinear B C W Y g x)).symm ▸ zero_mem _
    · rw [directSumBilinear_directSumInj]
      exact (g j).map_grading _ _ ((tensorPure (ofTensorModule B C (Y j)) W).map_grading p q x
        ⟨z, hz⟩)
    · exact (map_add (directSumBilinear B C W Y g x) y₁ y₂).symm ▸ add_mem h₁ h₂
  map_d p x y := by exact d_directSumBilinear B C W Y g p x y
  balance p q n x y b := by
    rw [← leftActionTotal_apply_coe B C (ofTensorModule B C (directSumObj Y)).rightModule
      (ofTensorModule B C (directSumObj Y)).leftAction.1 b y]
    let L := leftActionTotal B C (ofTensorModule B C (directSumObj Y)).rightModule
      (ofTensorModule B C (directSumObj Y)).leftAction.1 (b : B.A)
    refine directSumObj_induction_of_mem (p := fun y ↦
      directSumBilinear B C W Y g (MulOpposite.op (b : B.A) • (x : W.M)) y =
      directSumBilinear B C W Y g x (L y)) Y y.2 ?_ (fun j z hz ↦ ?_) fun y₁ y₂ h₁ h₂ ↦ ?_
    · simp only [map_zero]
    · have h := (ofTensorHom B C (directSumInj Y j)).map_left n q b ⟨z, hz⟩
      rw [← leftActionTotal_apply_coe, ← leftActionTotal_apply_coe] at h
      have hb := (tensorPure (ofTensorModule B C (Y j)) W).balance p q n x ⟨z, hz⟩ b
      rw [← leftActionTotal_apply_coe] at hb
      exact (directSumBilinear_directSumInj B C W Y g _ j z).trans ((congrArg (g j).toFun hb).trans
        ((directSumBilinear_directSumInj B C W Y g x j _).symm.trans (congrArg _ h)))
    · simp only [map_add, h₁, h₂]
  map_right x y c := by exact directSumBilinear_op_smul_right B C W Y g x y c

/-- The homomorphism `W ⊗_B (⨁ᵢ Yᵢ) ⟶ T` given by homomorphisms `gᵢ : W ⊗_B Yᵢ ⟶ T`. -/
def tensorDirectSumDesc : tensorObj (ofTensorModule B C (directSumObj Y)) W ⟶ T :=
  ((tensorDGFunctor (ofTensorModule B C (directSumObj Y))).universal W T
    (directSumBalanced B C W Y g)).choose

/-- The value of `tensorDirectSumDesc` on a pure tensor. -/
theorem tensorDirectSumDesc_pure (x : W.M) (y : (directSumObj Y).M) :
    (tensorDirectSumDesc B C W Y g).toFun
        ((tensorPure (ofTensorModule B C (directSumObj Y)) W).toLinearMap x y) =
      directSumBilinear B C W Y g x y :=
  ((tensorDGFunctor (ofTensorModule B C (directSumObj Y))).universal W T
    (directSumBalanced B C W Y g)).choose_spec.1 x y

/-- The module `W ⊗_B (⨁ᵢ Yᵢ)` is the direct sum of the modules `W ⊗_B Yᵢ`. -/
def isColimitTensorBimoduleFunctorDirectSumCofan :
    IsColimit (Cofan.mk (f := fun i ↦ (tensorBimoduleFunctor B C W).obj (Y i))
      ((tensorBimoduleFunctor B C W).obj (directSumObj Y))
      fun i ↦ (tensorBimoduleFunctor B C W).map (directSumInj Y i)) := by
  have hmap (j : ι) (x : W.M) (z : (Y j).M) :=
    tensorBimoduleFunctor_map_pure B C W (directSumInj Y j) x z
  refine Cofan.IsColimit.mk _ (fun s ↦ tensorDirectSumDesc B C W Y fun i ↦ s.inj i) (fun s j ↦ ?_)
    fun s m hm ↦ ?_
  · refine tensorObj_hom_ext (ofTensorModule B C (Y j)) W _ _ fun x z ↦ ?_
    exact (congrArg _ (hmap j x z)).trans
      ((tensorDirectSumDesc_pure B C W Y (fun i ↦ s.inj i) x _).trans
      (directSumBilinear_directSumInj B C W Y (fun i ↦ s.inj i) x j z))
  · refine tensorObj_hom_ext (ofTensorModule B C (directSumObj Y)) W _ _ fun x y ↦ ?_
    refine Eq.trans ?_ (tensorDirectSumDesc_pure B C W Y (fun i ↦ s.inj i) x y).symm
    let P := (tensorPure (ofTensorModule B C (directSumObj Y)) W).toLinearMap x
    refine LinearMap.congr_fun (f := m.toFun ∘ₗ P) (DirectSum.linearMap_ext R fun j ↦
      LinearMap.ext fun z ↦ ?_) y
    exact (congrArg m.toFun (hmap j x z).symm).trans
      ((congrArg (fun f : tensorObj (ofTensorModule B C (Y j)) W ⟶ s.pt ↦
      f.toFun ((tensorPure (ofTensorModule B C (Y j)) W).toLinearMap x z)) (hm j)).trans
        (directSumBilinear_directSumInj B C W Y (fun i ↦ s.inj i) x j z).symm)

omit [DecidableEq ι] in
/-- The functor `W ⊗_B -` preserves direct sums. -/
theorem preservesColimit_tensorBimoduleFunctor :
    PreservesColimit (Discrete.functor Y) (tensorBimoduleFunctor B C W) := by
  classical
  exact preservesColimit_of_preserves_colimit_cocone (isColimitDirectSumObj Y)
    ((Cofan.isColimitMapCoconeEquiv (tensorBimoduleFunctor B C W) Y
      (Cofan.mk (directSumObj Y) (directSumInj Y))).symm
        (isColimitTensorBimoduleFunctorDirectSumCofan B C W Y))

end DifferentialGraded.Bimodule
