/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorGradedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleAdmissible
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorHom
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorBimoduleMap

/-!
# Tensoring a graded homomorphism of bimodules

Let `s : N ⟶ N'` be a graded homomorphism of differential graded `(A, B)`-bimodules: it has degree
zero and commutes with both actions, but not necessarily with the differentials. For a right
differential graded `A`-module `M` it induces a graded homomorphism `M ⊗_A N ⟶ M ⊗_A N'`,
`x ⊗ y ↦ x ⊗ s y`. So an admissible short exact sequence of bimodules stays admissible after
tensoring with `M`.

The universal property of `M ⊗_A N` gives only homomorphisms that commute with the differentials.
The map is therefore obtained from the isomorphism `Hom^•_B(M ⊗_A N, P) ≅ Hom^•_A(M, Hom^•_B(N, P))`
in degree zero.

## Main definitions

* `DifferentialGraded.Bimodule.tensorGradedHomOfBimodule`: the graded homomorphism `M ⊗_A s`

## References

* [Stacks Project, Tag 09LM](https://stacks.math.columbia.edu/tag/09LM)
* [Stacks Project, Tag 09LN](https://stacks.math.columbia.edu/tag/09LN)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, u} R}

/-- For a graded homomorphism `s : N ⟶ N'` of bimodules and a homogeneous `x ∈ M^p` the map
`y ↦ x ⊗ s y` is a homogeneous right `B`-linear map `N ⟶ M ⊗_A N'` of degree `p + 0`. -/
def gradedPairHom (N N' : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    (s : GradedHom A B N N') {p : ℤ} (x : M.grading p) :
    HomogeneousMap B N.rightModule (tensorObj N' M) (p + 0) :=
  ⟨((tensorPure N' M).toLinearMap (x : M.M)).comp s.rightHom.toFun, by
    rw [mem_homogeneousMapSubmodule]
    refine ⟨fun q y hy ↦ ?_, fun b y ↦ ?_⟩
    · have h := (tensorPure N' M).map_grading p q x
        (⟨s.rightHom.toFun y, s.rightHom.map_grading q y hy⟩ : N'.rightModule.grading q)
      rwa [show p + q = q + (p + 0) from by ring] at h
    · change (tensorPure N' M).toLinearMap (x : M.M)
        (s.rightHom.toFun (MulOpposite.op b • y)) = _
      rw [s.rightHom.map_smul y b]
      exact (tensorPure N' M).map_right (x : M.M) (s.rightHom.toFun y) b⟩

/-- The pairing `y ↦ x ⊗ s y`, evaluated at `y`. -/
@[simp] theorem gradedPairHom_val (N N' : Bimodule A B)
    (M : DifferentialGradedModule.{u, u, u} A) (s : GradedHom A B N N') {p : ℤ}
    (x : M.grading p) (y : N.rightModule.M) :
    (gradedPairHom N N' M s x).1 y =
      (tensorPure N' M).toLinearMap (x : M.M) (s.rightHom.toFun y) := rfl

/-- The pairing `y ↦ x ⊗ s y` is additive in `x`. -/
theorem gradedPairHom_add (N N' : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    (s : GradedHom A B N N') {p : ℤ} (x x' : M.grading p) :
    gradedPairHom N N' M s (x + x') =
      gradedPairHom N N' M s x + gradedPairHom N N' M s x' :=
  Subtype.ext (LinearMap.ext fun y ↦ by
    change (tensorPure N' M).toLinearMap ((x : M.M) + (x' : M.M)) _ = _
    rw [map_add]
    rfl)

/-- The pairing `y ↦ x ⊗ s y` is `R`-linear in `x`. -/
theorem gradedPairHom_smul (N N' : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    (s : GradedHom A B N N') {p : ℤ} (r : R) (x : M.grading p) :
    gradedPairHom N N' M s (r • x) = r • gradedPairHom N N' M s x :=
  Subtype.ext (LinearMap.ext fun y ↦ by
    change (tensorPure N' M).toLinearMap (r • (x : M.M)) _ = _
    rw [map_smul]
    rfl)

/-- The degree-`p` component of `x ↦ (y ↦ x ⊗ s y)`. -/
def gradedCurryComponent (N N' : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    (s : GradedHom A B N N') (p : ℤ) :
    M.grading p →ₗ[R] (homPresentation N (tensorObj N' M)).module.M where
  toFun x :=
    ((((homPresentation N (tensorObj N' M)).homogeneousEquiv (p + 0)).symm
      (gradedPairHom N N' M s x)) : (homPresentation N (tensorObj N' M)).module.M)
  map_add' x x' := by
    change ((((homPresentation N (tensorObj N' M)).homogeneousEquiv (p + 0)).symm
      (gradedPairHom N N' M s (x + x'))) :
        (homPresentation N (tensorObj N' M)).module.M) = _
    rw [gradedPairHom_add]
    exact congrArg Subtype.val (map_add _ _ _)
  map_smul' r x := by
    change ((((homPresentation N (tensorObj N' M)).homogeneousEquiv (p + 0)).symm
      (gradedPairHom N N' M s (r • x))) :
        (homPresentation N (tensorObj N' M)).module.M) = _
    rw [gradedPairHom_smul]
    exact congrArg Subtype.val (map_smul _ r _)

/-- The underlying linear map of `x ↦ (y ↦ x ⊗ s y)`. -/
def gradedCurryLinear (N N' : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    (s : GradedHom A B N N') :
    M.M →ₗ[R] (homPresentation N (tensorObj N' M)).module.M :=
  (DirectSum.toModule R ℤ _ (gradedCurryComponent N N' M s)).comp
    (DirectSum.decomposeLinearEquiv M.grading).toLinearMap

/-- On a homogeneous `x ∈ M^p` the map `x ↦ (y ↦ x ⊗ s y)` is its degree-`p` component. -/
theorem gradedCurryLinear_apply (N N' : Bimodule A B)
    (M : DifferentialGradedModule.{u, u, u} A) (s : GradedHom A B N N') (p : ℤ) (x : M.M)
    (hx : x ∈ M.grading p) :
    gradedCurryLinear N N' M s x =
      ((((homPresentation N (tensorObj N' M)).homogeneousEquiv (p + 0)).symm
        (gradedPairHom N N' M s ⟨x, hx⟩)) :
          (homPresentation N (tensorObj N' M)).module.M) := by
  change (DirectSum.toModule R ℤ _ (gradedCurryComponent N N' M s))
    ((DirectSum.decomposeLinearEquiv M.grading) ((⟨x, hx⟩ : M.grading p) : M.M)) = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe]
  exact DirectSum.toModule_lof ..

/-- The map `x ↦ (y ↦ x ⊗ s y)` carries `M^p` into the degree-`p + 0` part of the internal
hom. -/
theorem gradedCurryLinear_mem (N N' : Bimodule A B)
    (M : DifferentialGradedModule.{u, u, u} A) (s : GradedHom A B N N') (p : ℤ) (x : M.M)
    (hx : x ∈ M.grading p) :
    gradedCurryLinear N N' M s x ∈
      (homPresentation N (tensorObj N' M)).module.grading (p + 0) := by
  rw [gradedCurryLinear_apply N N' M s p x hx]
  exact ((((homPresentation N (tensorObj N' M)).homogeneousEquiv (p + 0)).symm
    (gradedPairHom N N' M s ⟨x, hx⟩))).property

/-- The homogeneous map that the value at a homogeneous element presents is `y ↦ x ⊗ s y`. -/
theorem homogeneousEquiv_gradedCurryLinear (N N' : Bimodule A B)
    (M : DifferentialGradedModule.{u, u, u} A) (s : GradedHom A B N N') (p : ℤ) (x : M.M)
    (hx : x ∈ M.grading p) (y : N.rightModule.M) :
    ((homPresentation N (tensorObj N' M)).homogeneousEquiv (p + 0)
        ⟨gradedCurryLinear N N' M s x, gradedCurryLinear_mem N N' M s p x hx⟩).1 y =
      (tensorPure N' M).toLinearMap x (s.rightHom.toFun y) := by
  have h : (⟨gradedCurryLinear N N' M s x, gradedCurryLinear_mem N N' M s p x hx⟩ :
        (homPresentation N (tensorObj N' M)).module.grading (p + 0)) =
      ((homPresentation N (tensorObj N' M)).homogeneousEquiv (p + 0)).symm
        (gradedPairHom N N' M s ⟨x, hx⟩) :=
    Subtype.ext (gradedCurryLinear_apply N N' M s p x hx)
  rw [h]
  exact LinearMap.congr_fun (congrArg Subtype.val (LinearEquiv.apply_symm_apply ..)) y

/-- The assembled map respects the right `A`-action on homogeneous elements: the pure tensors are
balanced over `A` and `s` commutes with the left `A`-action. -/
theorem gradedCurryLinear_op_smul_homogeneous (N N' : Bimodule A B)
    (M : DifferentialGradedModule.{u, u, u} A) (s : GradedHom A B N N') (p m : ℤ) (x : M.M)
    (hx : x ∈ M.grading p) (a : A.A) (ha : a ∈ A.grading m) :
    gradedCurryLinear N N' M s (MulOpposite.op a • x) =
      MulOpposite.op a • gradedCurryLinear N N' M s x := by
  have hsm : MulOpposite.op a • x ∈ M.grading (p + m) := M.smul_mem p m x a hx ha
  have hL : gradedCurryLinear N N' M s (MulOpposite.op a • x) ∈
      (homPresentation N (tensorObj N' M)).module.grading (p + m + 0) :=
    gradedCurryLinear_mem N N' M s (p + m) _ hsm
  have hR0 : MulOpposite.op a • gradedCurryLinear N N' M s x ∈
      (homPresentation N (tensorObj N' M)).module.grading (p + 0 + m) :=
    (homPresentation N (tensorObj N' M)).module.smul_mem (p + 0) m _ a
      (gradedCurryLinear_mem N N' M s p x hx) ha
  refine (homPresentation N (tensorObj N' M)).coe_eq_of_homogeneousEquiv
    (show p + m + 0 = p + 0 + m by ring) ⟨_, hL⟩ ⟨_, hR0⟩ fun q y ↦ ?_
  rw [homogeneousEquiv_gradedCurryLinear N N' M s (p + m) _ hsm,
    (homPresentation N (tensorObj N' M)).map_smul (p + 0) m q
      ⟨gradedCurryLinear N N' M s x, gradedCurryLinear_mem N N' M s p x hx⟩ ⟨a, ha⟩ y,
    homogeneousEquiv_gradedCurryLinear N N' M s p x hx, s.map_left m q ⟨a, ha⟩ y]
  exact (tensorPure N' M).balance p q m ⟨x, hx⟩
    ⟨s.rightHom.toFun (y : N.rightModule.M),
      s.rightHom.map_grading q (y : N.rightModule.M) y.property⟩ ⟨a, ha⟩

/-- The map `x ↦ (y ↦ x ⊗ s y)` as a homogeneous right `A`-linear map `M ⟶ Hom^•_B(N, M ⊗_A N')` of
degree zero. -/
def tensorGradedCurry (N N' : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    (s : GradedHom A B N N') :
    HomogeneousMap A M (homPresentation N (tensorObj N' M)).module 0 :=
  ⟨gradedCurryLinear N N' M s, by
    rw [mem_homogeneousMapSubmodule]
    refine ⟨fun i x hx ↦ gradedCurryLinear_mem N N' M s i x hx, fun a x ↦ ?_⟩
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp
    | @homogeneous p x =>
      induction a using DirectSum.Decomposition.inductionOn A.grading with
      | zero => simp
      | @homogeneous m a =>
        exact gradedCurryLinear_op_smul_homogeneous N N' M s p m (x : M.M) x.property
          (a : A.A) a.property
      | add a b hb hc =>
        simpa only [MulOpposite.op_add, add_smul, map_add] using congrArg₂ (· + ·) hb hc
    | add x y hx hy => simpa only [map_add, smul_add] using congrArg₂ (· + ·) hx hy⟩

/-- The homogeneous map `M ⊗_A s : M ⊗_A N ⟶ M ⊗_A N'` of degree zero. -/
def tensorGradedHomogeneous (N N' : Bimodule A B)
    (M : DifferentialGradedModule.{u, u, u} A) (s : GradedHom A B N N') :
    HomogeneousMap B (tensorObj N M) (tensorObj N' M) 0 :=
  ((exists_tensorHomComplexIso N M (tensorObj N' M)).choose 0).symm
    (tensorGradedCurry N N' M s)

/-- The map `M ⊗_A s` sends `x ⊗ y` to `x ⊗ s y`. -/
theorem tensorGradedHomogeneous_pure (N N' : Bimodule A B)
    (M : DifferentialGradedModule.{u, u, u} A) (s : GradedHom A B N N') (x : M.M)
    (y : N.rightModule.M) :
    (tensorGradedHomogeneous N N' M s).1 ((tensorPure N M).toLinearMap x y) =
      (tensorPure N' M).toLinearMap x (s.rightHom.toFun y) := by
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | @homogeneous p x =>
    obtain ⟨hpure, -⟩ := (exists_tensorHomComplexIso N M (tensorObj N' M)).choose_spec
    have hinv : (exists_tensorHomComplexIso N M (tensorObj N' M)).choose 0
        (tensorGradedHomogeneous N N' M s) = tensorGradedCurry N N' M s :=
      LinearEquiv.apply_symm_apply _ _
    have h := hpure 0 p (tensorGradedHomogeneous N N' M s) (x : M.M) x.property y
    rw [hinv] at h
    rw [← h]
    exact homogeneousEquiv_gradedCurryLinear N N' M s p (x : M.M) x.property y

/-- The graded homomorphism `M ⊗_A s : M ⊗_A N ⟶ M ⊗_A N'`, `x ⊗ y ↦ x ⊗ s y`. -/
def tensorGradedHomOfBimodule (N N' : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    (s : GradedHom A B N N') :
    DifferentialGradedModule.GradedHom (tensorObj N M) (tensorObj N' M) where
  toFun := (tensorGradedHomogeneous N N' M s).1
  map_smul x b := (tensorGradedHomogeneous N N' M s).2.2 b x
  map_grading i x hx := by
    have h := (tensorGradedHomogeneous N N' M s).2.1 i x hx
    rwa [add_zero] at h

/-- The underlying map of `M ⊗_A s`. -/
@[simp] theorem tensorGradedHomOfBimodule_toFun (N N' : Bimodule A B)
    (M : DifferentialGradedModule.{u, u, u} A) (s : GradedHom A B N N') :
    (tensorGradedHomOfBimodule N N' M s).toFun = (tensorGradedHomogeneous N N' M s).1 := rfl

/-- The map `M ⊗_A s` sends `x ⊗ y` to `x ⊗ s y`. -/
theorem tensorGradedHomOfBimodule_pure (N N' : Bimodule A B)
    (M : DifferentialGradedModule.{u, u, u} A) (s : GradedHom A B N N') (x : M.M)
    (y : N.rightModule.M) :
    (tensorGradedHomOfBimodule N N' M s).toFun ((tensorPure N M).toLinearMap x y) =
      (tensorPure N' M).toLinearMap x (s.rightHom.toFun y) :=
  tensorGradedHomogeneous_pure N N' M s x y

end DifferentialGraded.Bimodule

end
