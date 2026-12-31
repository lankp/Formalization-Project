/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorBimoduleShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorShift
public import Preliminaries.DifferentialGradedAlgebra.Module.BaseChangeRestriction
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorBimoduleVariable
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorPureSpan

/-!
# The tensor product commutes with the shift of the bimodule

Let `(B, d)` and `(C, d)` be differential graded algebras and `W` a right differential graded
`B`-module. For a right differential graded module `Y` over `Bᵒᵖ ⊗_R C`, that is, a
`(B, C)`-bimodule, there is an isomorphism `W ⊗_B (Y[k]) ≅ (W ⊗_B Y)[k]`, natural in `W`. It sends
`x ⊗ y` to `(-1)^{k·|x|} x ⊗ y`; the sign makes it compatible with the differentials and with the
left action of `B` on `Y[k]`.

## Main definitions

* `DifferentialGraded.Bimodule.tensorShiftTwistIso`: the isomorphism `W ⊗_B N' ≅ (W ⊗_B N)[k]` for a
  bimodule `N'` identified with `N[k]`
* `DifferentialGraded.Bimodule.tensorBimoduleShiftIso`: the isomorphism
  `W ⊗_B (Y[k]) ≅ (W ⊗_B Y)[k]`

## Main results

* `DifferentialGraded.Bimodule.tensorBimoduleShiftIso_naturality`: naturality in `W`

## References

* [Stacks Project, Tag 09LM](https://stacks.math.columbia.edu/tag/09LM)
* [Stacks Project, Tag 0FQJ](https://stacks.math.columbia.edu/tag/0FQJ)
* [Stacks Project, Tag 0BZ5](https://stacks.math.columbia.edu/tag/0BZ5)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] (B C : DifferentialGradedAlgebra.{u, u} R)

/-- The operator on `W` that is multiplication by `(-1)^{k·n}` on `W^n`. -/
def gradingSignLinearMap (W : DifferentialGradedModule.{u, u, u} B) (k : ℤ) : W.M →ₗ[R] W.M :=
  (DirectSum.toModule R ℤ W.M (fun n ↦
    ((k * n).negOnePow : ℤ) • (Submodule.subtype (W.grading n)))).comp
      (DirectSum.decomposeLinearEquiv W.grading).toLinearMap

/-- The operator `gradingSignLinearMap W k` is multiplication by `(-1)^{k·p}` on `W^p`. -/
theorem gradingSignLinearMap_apply (W : DifferentialGradedModule.{u, u, u} B) (k p : ℤ)
    (x : W.grading p) :
    gradingSignLinearMap B W k (x : W.M) = (k * p).negOnePow • (x : W.M) := by
  simp [gradingSignLinearMap, DirectSum.decomposeLinearEquiv_apply_coe, Units.smul_def]

/-- The signs `(-1)^{m(n+k)}` and `(-1)^{mn}` differ by `(-1)^{mk}`. -/
theorem negOnePow_shift_cancel (m n k : ℤ) :
    (m * k).negOnePow * (m * (n + k)).negOnePow = (m * n).negOnePow := by
  have h : m * k + m * (n + k) = m * n + (m * k + m * k) := by ring
  rw [← Int.negOnePow_add, h, Int.negOnePow_add, Int.negOnePow_add, Int.units_mul_self, mul_one]

/-- The homomorphism `V ⊗_B N ⟶ V' ⊗_B N` induced by `V ⟶ V'`. -/
def tensorModuleHom (N : Bimodule B C) {V V' : DifferentialGradedModule.{u, u, u} B} (ρ : V ⟶ V') :
    tensorObj N V ⟶ tensorObj N V' :=
  (tensorCompFunctor N).map ρ

/-- The ordinary tensor functor on a homomorphism of the module variable, on a pure tensor. -/
theorem tensorModuleHom_pure (N : Bimodule B C)
    {V V' : DifferentialGradedModule.{u, u, u} B} (ρ : V ⟶ V') (x : V.M)
    (y : N.rightModule.M) :
    (tensorModuleHom B C N ρ).toFun ((tensorPure N V).toLinearMap x y) =
      (tensorPure N V').toLinearMap (ρ.toFun x) y :=
  tensorCompFunctor_map_pure N ρ x y

section Generic

variable (W : DifferentialGradedModule.{u, u, u} B) (N NS : Bimodule B C) (k : ℤ)

/-- The twisted bilinear map `(x, y) ↦ (-1)^{k·|x|} · (x ⊗ e y)` underlying the comparison. -/
def tensorShiftTwistBilinear
    (e : NS.rightModule ≅ DifferentialGradedModule.shift N.rightModule k) :
    W.M →ₗ[R] NS.rightModule.M →ₗ[R] (tensorObj N W).M :=
  ((tensorPure N W).toLinearMap.comp (gradingSignLinearMap B W k)).compl₂ e.hom.toFun

/-- The twisted bilinear map on a homogeneous element of the module variable. -/
theorem tensorShiftTwistBilinear_apply (p : ℤ)
    (e : NS.rightModule ≅ DifferentialGradedModule.shift N.rightModule k)
    (x : W.grading p) (y : NS.rightModule.M) :
    tensorShiftTwistBilinear B C W N NS k e (x : W.M) y =
      (k * p).negOnePow • (tensorPure N W).toLinearMap (x : W.M) (e.hom.toFun y) := by
  simp only [tensorShiftTwistBilinear, LinearMap.compl₂_apply, LinearMap.comp_apply,
    gradingSignLinearMap_apply, map_zsmul_unit, LinearMap.smul_apply]

/-- The twisted bilinear map satisfies the Leibniz rule. -/
private theorem tensorShiftTwistBilinear_d
    (e : NS.rightModule ≅ DifferentialGradedModule.shift N.rightModule k) (p : ℤ)
    (x : W.grading p) (y : NS.rightModule.M) :
    (DifferentialGradedModule.shift (tensorObj N W) k).d
        (tensorShiftTwistBilinear B C W N NS k e (x : W.M) y) =
      tensorShiftTwistBilinear B C W N NS k e (W.d (x : W.M)) y +
        p.negOnePow • tensorShiftTwistBilinear B C W N NS k e (x : W.M) (NS.rightModule.d y) := by
  have hd := LinearMap.congr_fun e.hom.map_d y
  change e.hom.toFun (NS.rightModule.d y) =
    k.negOnePow • N.rightModule.d (e.hom.toFun y) at hd
  have hdx := tensorShiftTwistBilinear_apply B C W N NS k (p + 1) e
    ⟨W.d (x : W.M), W.d_mem p (x : W.M) x.property⟩ y
  rw [tensorShiftTwistBilinear_apply, tensorShiftTwistBilinear_apply, hdx]
  change k.negOnePow • (tensorObj N W).d
    ((k * p).negOnePow • (tensorPure N W).toLinearMap (x : W.M) (e.hom.toFun y)) = _
  rw [map_zsmul_unit, (tensorPure N W).map_d p x (e.hom.toFun y), hd]
  simp only [smul_add, mul_add, mul_one, Int.negOnePow_add,
    Units.smul_def, map_zsmul, mul_smul]
  simp only [smul_smul, mul_comm, mul_left_comm]

/-- Let `N'` be a bimodule with an isomorphism `e` of right modules to `N[k]` that is compatible
with the left actions up to sign. The map `(x, y) ↦ (-1)^{k·|x|} x ⊗ e y` is a balanced bilinear map
from `W` and `N'` to `(W ⊗_B N)[k]`. -/
def tensorShiftTwistBalanced
    (e : NS.rightModule ≅ DifferentialGradedModule.shift N.rightModule k)
    (he : ∀ (m n : ℤ) (b : B.grading m) (y : NS.rightModule.grading n),
      e.hom.toFun (leftActionTotal B C NS.rightModule NS.leftAction.1 (b : B.A)
          (y : NS.rightModule.M)) =
        (m * k).negOnePow • leftActionTotal B C N.rightModule N.leftAction.1 (b : B.A)
          (e.hom.toFun (y : NS.rightModule.M))) :
    BalancedBilinearMap W NS (DifferentialGradedModule.shift (tensorObj N W) k) where
  toLinearMap := tensorShiftTwistBilinear B C W N NS k e
  map_grading p q x y := by
    rw [tensorShiftTwistBilinear_apply]
    change _ ∈ (tensorObj N W).grading (p + q + k)
    rw [Units.smul_def]
    apply Submodule.smul_mem (((tensorObj N W).grading (p + q + k)).restrictScalars ℤ)
    change (tensorPure N W).toLinearMap (x : W.M) (e.hom.toFun (y : NS.rightModule.M)) ∈
      (tensorObj N W).grading (p + q + k)
    simpa only [add_assoc] using (tensorPure N W).map_grading p (q + k) x
      ⟨e.hom.toFun (y : NS.rightModule.M), e.hom.map_grading q (y : NS.rightModule.M) y.property⟩
  map_d p x y := by exact tensorShiftTwistBilinear_d B C W N NS k e p x y
  balance p q m x y b := by
    have hx := tensorShiftTwistBilinear_apply B C W N NS k (p + m) e
      ⟨MulOpposite.op (b : B.A) • (x : W.M),
        W.smul_mem p m (x : W.M) (b : B.A) x.property b.property⟩ y
    rw [hx, tensorShiftTwistBilinear_apply, ← leftActionTotal_apply_coe B C NS.rightModule
      NS.leftAction.1 b y, he,
      tensorPure_balance_leftActionTotal N W b x (e.hom.toFun (y : NS.rightModule.M))]
    simp only [map_zsmul_unit, mul_add, Int.negOnePow_add, mul_smul, mul_comm k m]
  map_right x y b := by
    change (tensorPure N W).toLinearMap (gradingSignLinearMap B W k x)
      (e.hom.toFun (MulOpposite.op b • y)) = _
    rw [e.hom.map_smul]
    exact (tensorPure N W).map_right ..

/-- The homomorphism `W ⊗_B N' ⟶ (W ⊗_B N)[k]`, `x ⊗ y ↦ (-1)^{k·|x|} x ⊗ e y`. -/
def tensorShiftTwistHom
    (e : NS.rightModule ≅ DifferentialGradedModule.shift N.rightModule k)
    (he : ∀ (m n : ℤ) (b : B.grading m) (y : NS.rightModule.grading n),
      e.hom.toFun (leftActionTotal B C NS.rightModule NS.leftAction.1 (b : B.A)
          (y : NS.rightModule.M)) =
        (m * k).negOnePow • leftActionTotal B C N.rightModule N.leftAction.1 (b : B.A)
          (e.hom.toFun (y : NS.rightModule.M))) :
    tensorObj NS W ⟶ DifferentialGradedModule.shift (tensorObj N W) k :=
  ((tensorDGFunctor NS).universal W _ (tensorShiftTwistBalanced B C W N NS k e he)).choose

/-- The twisted comparison on a pure tensor. -/
theorem tensorShiftTwistHom_pure
    (e : NS.rightModule ≅ DifferentialGradedModule.shift N.rightModule k)
    (he : ∀ (m n : ℤ) (b : B.grading m) (y : NS.rightModule.grading n),
      e.hom.toFun (leftActionTotal B C NS.rightModule NS.leftAction.1 (b : B.A)
          (y : NS.rightModule.M)) =
        (m * k).negOnePow • leftActionTotal B C N.rightModule N.leftAction.1 (b : B.A)
          (e.hom.toFun (y : NS.rightModule.M)))
    (p : ℤ) (x : W.grading p) (y : NS.rightModule.M) :
    (tensorShiftTwistHom B C W N NS k e he).toFun
        ((tensorPure NS W).toLinearMap (x : W.M) y) =
      (k * p).negOnePow • (tensorPure N W).toLinearMap (x : W.M) (e.hom.toFun y) :=
  (((tensorDGFunctor NS).universal W _
    (tensorShiftTwistBalanced B C W N NS k e he)).choose_spec.1 (x : W.M) y).trans
      (tensorShiftTwistBilinear_apply B C W N NS k p e x y)

end Generic

section Cancel

variable {A : DifferentialGradedAlgebra.{u, u} R}

/-- The isomorphism `N ≅ M[-k]` attached to an isomorphism `M ≅ N[k]`. -/
def shiftIsoInverse {M N : DifferentialGradedModule.{u, u, u} A} (k : ℤ)
    (e : M ≅ DifferentialGradedModule.shift N k) :
    N ≅ DifferentialGradedModule.shift M (-k) :=
  ((shiftFunctorCompIsoId (DifferentialGradedModule.{u, u, u} A) k (-k) (by lia)).app N).symm ≪≫
    (DifferentialGradedModule.shiftFunctor A (-k)).mapIso e.symm

/-- The map underlying `shiftIsoInverse k e` is the inverse of `e`. -/
theorem shiftIsoInverse_hom {M N : DifferentialGradedModule.{u, u, u} A} (k : ℤ)
    (e : M ≅ DifferentialGradedModule.shift N k) :
    (shiftIsoInverse k e).hom.toFun = e.inv.toFun := by
  ext x
  exact congrArg e.inv.toFun (shiftFunctorCompIsoId_inv_toFun N k (-k) (by lia) x)

end Cancel

section Iso

variable (W : DifferentialGradedModule.{u, u, u} B) (N NS : Bimodule B C) (k : ℤ)

/-- If `e` is compatible with the left actions up to the sign for `k`, then its inverse is so for
`-k`. -/
theorem shiftIsoInverse_leftActionTotal
    (e : NS.rightModule ≅ DifferentialGradedModule.shift N.rightModule k)
    (he : ∀ (m n : ℤ) (b : B.grading m) (y : NS.rightModule.grading n),
      e.hom.toFun (leftActionTotal B C NS.rightModule NS.leftAction.1 (b : B.A)
          (y : NS.rightModule.M)) =
        (m * k).negOnePow • leftActionTotal B C N.rightModule N.leftAction.1 (b : B.A)
          (e.hom.toFun (y : NS.rightModule.M)))
    (m n : ℤ) (b : B.grading m) (y : N.rightModule.grading n) :
    (shiftIsoInverse k e).hom.toFun
        (leftActionTotal B C N.rightModule N.leftAction.1 (b : B.A) (y : N.rightModule.M)) =
      (m * (-k)).negOnePow • leftActionTotal B C NS.rightModule NS.leftAction.1 (b : B.A)
        ((shiftIsoInverse k e).hom.toFun (y : N.rightModule.M)) := by
  rw [shiftIsoInverse_hom]
  have hid (x : N.rightModule.M) : e.hom.toFun (e.inv.toFun x) = x :=
    (DifferentialGradedModule.isoToLinearEquiv e).right_inv x
  let z : NS.rightModule.grading (n - k) :=
    ⟨e.inv.toFun (y : N.rightModule.M),
      e.inv.map_grading (n - k) (y : N.rightModule.M)
        (by simpa only [DifferentialGradedModule.shift_grading, sub_add_cancel]
          using y.property)⟩
  have hz : e.hom.toFun (z : NS.rightModule.M) = (y : N.rightModule.M) := hid _
  have hh := he m (n - k) b z
  apply (DifferentialGradedModule.isoToLinearEquiv e).injective
  change e.hom.toFun (e.inv.toFun _) = e.hom.toFun _
  rw [hid, map_zsmul_unit, hh, hz, smul_smul, ← Int.negOnePow_add]
  simp

private theorem tensorShiftTwistHom_toFun_toFun {k l : ℤ} (hkl : l + k = 0)
    (e : NS.rightModule ≅ DifferentialGradedModule.shift N.rightModule k)
    (he : ∀ (m n : ℤ) (b : B.grading m) (y : NS.rightModule.grading n),
      e.hom.toFun (leftActionTotal B C NS.rightModule NS.leftAction.1 (b : B.A)
          (y : NS.rightModule.M)) =
        (m * k).negOnePow • leftActionTotal B C N.rightModule N.leftAction.1 (b : B.A)
          (e.hom.toFun (y : NS.rightModule.M)))
    (e' : N.rightModule ≅ DifferentialGradedModule.shift NS.rightModule l)
    (he' : ∀ (m n : ℤ) (b : B.grading m) (y : N.rightModule.grading n),
      e'.hom.toFun (leftActionTotal B C N.rightModule N.leftAction.1 (b : B.A)
          (y : N.rightModule.M)) =
        (m * l).negOnePow • leftActionTotal B C NS.rightModule NS.leftAction.1 (b : B.A)
          (e'.hom.toFun (y : N.rightModule.M)))
    (h : ∀ y, e'.hom.toFun (e.hom.toFun y) = y) (z : (tensorObj NS W).M) :
    (tensorShiftTwistHom B C W NS N l e' he').toFun
      ((tensorShiftTwistHom B C W N NS k e he).toFun z) = z := by
  refine LinearMap.congr_fun (tensorObj_linearMap_ext NS W
    ((tensorShiftTwistHom B C W NS N l e' he').toFun ∘ₗ
      (tensorShiftTwistHom B C W N NS k e he).toFun) LinearMap.id fun x y ↦ ?_) z
  change (tensorShiftTwistHom B C W NS N l e' he').toFun
    ((tensorShiftTwistHom B C W N NS k e he).toFun ((tensorPure NS W).toLinearMap x y)) =
      (tensorPure NS W).toLinearMap x y
  induction x using DirectSum.Decomposition.inductionOn W.grading with
  | zero => simp
  | add x z hx hz => simp [hx, hz]
  | @homogeneous p x =>
    rw [tensorShiftTwistHom_pure B C W N NS k e he, map_zsmul_unit,
      tensorShiftTwistHom_pure B C W NS N l, smul_smul, ← Int.negOnePow_add, ← add_mul,
      add_comm k, hkl, zero_mul, Int.negOnePow_zero, one_smul, h]

/-- The isomorphism `W ⊗_B N' ≅ (W ⊗_B N)[k]`, `x ⊗ y ↦ (-1)^{k·|x|} x ⊗ e y`. -/
def tensorShiftTwistIso
    (e : NS.rightModule ≅ DifferentialGradedModule.shift N.rightModule k)
    (he : ∀ (m n : ℤ) (b : B.grading m) (y : NS.rightModule.grading n),
      e.hom.toFun (leftActionTotal B C NS.rightModule NS.leftAction.1 (b : B.A)
          (y : NS.rightModule.M)) =
        (m * k).negOnePow • leftActionTotal B C N.rightModule N.leftAction.1 (b : B.A)
          (e.hom.toFun (y : NS.rightModule.M))) :
    tensorObj NS W ≅ DifferentialGradedModule.shift (tensorObj N W) k :=
  let g := tensorShiftTwistHom B C W NS N (-k) (shiftIsoInverse k e)
    (shiftIsoInverse_leftActionTotal B C N NS k e he)
  { hom := tensorShiftTwistHom B C W N NS k e he
    inv :=
      { toFun := g.toFun
        map_smul := g.map_smul
        map_grading n x hx := by simpa using g.map_grading (n + k) x hx
        map_d := by
          ext x
          have h := LinearMap.congr_fun g.map_d x
          change g.toFun ((tensorObj N W).d x) =
            (-k).negOnePow • (tensorObj NS W).d (g.toFun x) at h
          change g.toFun (k.negOnePow • _) = _
          rw [map_zsmul_unit, h, smul_smul, ← Int.negOnePow_add]
          simp }
    hom_inv_id := DifferentialGradedModule.Hom.ext <| LinearMap.ext fun z ↦ by
      refine tensorShiftTwistHom_toFun_toFun B C W N NS (by lia) e he (shiftIsoInverse k e)
        (shiftIsoInverse_leftActionTotal B C N NS k e he) (fun y ↦ ?_) z
      rw [shiftIsoInverse_hom]
      exact (DifferentialGradedModule.isoToLinearEquiv e).left_inv y
    inv_hom_id := DifferentialGradedModule.Hom.ext <| LinearMap.ext fun z ↦ by
      refine tensorShiftTwistHom_toFun_toFun B C W NS N (by lia) (shiftIsoInverse k e)
        (shiftIsoInverse_leftActionTotal B C N NS k e he) e he (fun y ↦ ?_) z
      rw [shiftIsoInverse_hom]
      exact (DifferentialGradedModule.isoToLinearEquiv e).right_inv y }

/-- The isomorphism `W ⊗_B N' ≅ (W ⊗_B N)[k]` is natural in `W`. -/
theorem tensorShiftTwistIso_naturality
    {W W' : DifferentialGradedModule.{u, u, u} B} (ρ : W ⟶ W') (N NS : Bimodule B C) (k : ℤ)
    (e : NS.rightModule ≅ DifferentialGradedModule.shift N.rightModule k)
    (he : ∀ (m n : ℤ) (b : B.grading m) (y : NS.rightModule.grading n),
      e.hom.toFun (leftActionTotal B C NS.rightModule NS.leftAction.1 (b : B.A)
          (y : NS.rightModule.M)) =
        (m * k).negOnePow • leftActionTotal B C N.rightModule N.leftAction.1 (b : B.A)
          (e.hom.toFun (y : NS.rightModule.M))) :
    tensorModuleHom B C NS ρ ≫ (tensorShiftTwistIso B C W' N NS k e he).hom =
      (tensorShiftTwistIso B C W N NS k e he).hom ≫
        (DifferentialGradedModule.shiftFunctor C k).map (tensorModuleHom B C N ρ) := by
  refine tensorObj_hom_ext NS W _ _ fun x y ↦ ?_
  change (tensorShiftTwistHom B C W' N NS k e he).toFun
      ((tensorModuleHom B C NS ρ).toFun ((tensorPure NS W).toLinearMap x y)) =
    (tensorModuleHom B C N ρ).toFun ((tensorShiftTwistHom B C W N NS k e he).toFun
      ((tensorPure NS W).toLinearMap x y))
  induction x using DirectSum.Decomposition.inductionOn W.grading with
  | zero => simp
  | add x z hx hz => simp [hx, hz]
  | @homogeneous p x =>
    rw [tensorModuleHom_pure B C NS ρ, tensorShiftTwistHom_pure B C W' N NS k e he p
      ⟨ρ.toFun (x : W.M), ρ.map_grading p (x : W.M) x.property⟩,
      tensorShiftTwistHom_pure B C W N NS k e he, map_zsmul_unit,
      tensorModuleHom_pure B C N ρ]

end Iso

/-- The right `C`-module underlying the bimodule of `Y[k]` is the shift of the one underlying the
bimodule of `Y`. -/
def ofTensorModuleShiftRightIso (Y : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C))
    (k : ℤ) :
    (ofTensorModule B C (DifferentialGradedModule.shift Y k)).rightModule ≅
      DifferentialGradedModule.shift (ofTensorModule B C Y).rightModule k :=
  DifferentialGradedModule.restrictScalarsShiftIso
    (DifferentialGradedAlgebra.tensorIncludeRightHom (oppAlgebra B) C) Y k

/-- The left actions of `B` on the bimodules of `Y[k]` and `Y` differ by the sign `(-1)^{m·k}` on
`B^m`. -/
theorem ofTensorModuleShiftRightIso_leftActionTotal
    (Y : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)) (k m n : ℤ) (b : B.grading m)
    (y : (ofTensorModule B C (DifferentialGradedModule.shift Y k)).rightModule.grading n) :
    (ofTensorModuleShiftRightIso B C Y k).hom.toFun
        (leftActionTotal B C (ofTensorModule B C (DifferentialGradedModule.shift Y k)).rightModule
          (ofTensorModule B C (DifferentialGradedModule.shift Y k)).leftAction.1 (b : B.A)
          (y : (ofTensorModule B C (DifferentialGradedModule.shift Y k)).rightModule.M)) =
      (m * k).negOnePow • leftActionTotal B C (ofTensorModule B C Y).rightModule
        (ofTensorModule B C Y).leftAction.1 (b : B.A)
        ((ofTensorModuleShiftRightIso B C Y k).hom.toFun
          (y : (ofTensorModule B C (DifferentialGradedModule.shift Y k)).rightModule.M)) := by
  have hy : ((y : (ofTensorModule B C (DifferentialGradedModule.shift Y k)).rightModule.M) : Y.M)
      ∈ (ofTensorModule B C Y).rightModule.grading (n + k) := y.property
  have h1 := ofTensorModule_leftActionTotal_apply B C (DifferentialGradedModule.shift Y k) b y
  have h2 := ofTensorModule_leftActionTotal_apply B C Y b
    (⟨(y : (ofTensorModule B C (DifferentialGradedModule.shift Y k)).rightModule.M), hy⟩ :
      (ofTensorModule B C Y).rightModule.grading (n + k))
  exact h1.trans ((congrArg ((m * k).negOnePow • ·) h2).trans
    (by rw [smul_smul, negOnePow_shift_cancel])).symm

/-- The isomorphism `W ⊗_B (Y[k]) ≅ (W ⊗_B Y)[k]` for a right differential graded `Bᵒᵖ ⊗_R C`-module
`Y`. -/
def tensorBimoduleShiftIso (W : DifferentialGradedModule.{u, u, u} B)
    (Y : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)) (k : ℤ) :
    (tensorBimoduleFunctor B C W).obj (DifferentialGradedModule.shift Y k) ≅
      DifferentialGradedModule.shift ((tensorBimoduleFunctor B C W).obj Y) k :=
  tensorShiftTwistIso B C W (ofTensorModule B C Y)
    (ofTensorModule B C (DifferentialGradedModule.shift Y k)) k
    (ofTensorModuleShiftRightIso B C Y k) (ofTensorModuleShiftRightIso_leftActionTotal B C Y k)

/-- The isomorphism `W ⊗_B (Y[k]) ≅ (W ⊗_B Y)[k]` is natural in `W`. -/
theorem tensorBimoduleShiftIso_naturality
    {W W' : DifferentialGradedModule.{u, u, u} B} (ρ : W ⟶ W')
    (Y : DifferentialGradedModule.{u, u, u} (tensorAlgebra B C)) (k : ℤ) :
    (tensorBimoduleNatTrans B C ρ).app (DifferentialGradedModule.shift Y k) ≫
        (tensorBimoduleShiftIso B C W' Y k).hom =
      (tensorBimoduleShiftIso B C W Y k).hom ≫
        (DifferentialGradedModule.shiftFunctor C k).map ((tensorBimoduleNatTrans B C ρ).app Y) :=
  tensorShiftTwistIso_naturality B C ρ (ofTensorModule B C Y)
    (ofTensorModule B C (DifferentialGradedModule.shift Y k)) k
    (ofTensorModuleShiftRightIso B C Y k)
    (ofTensorModuleShiftRightIso_leftActionTotal B C Y k)

end DifferentialGraded.Bimodule

end
