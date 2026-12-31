/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.Quotient
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorPureSpan
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorShift
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedRestriction
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomPrecompositionFunctor
public import Preliminaries.Tags.StacksAttribute

/-!
# The adjunction between tensor product and Hom for differential graded bimodules

Let `N` be a differential graded `(A, B)`-bimodule, `M` a right differential graded `A`-module and
`P` a right differential graded `B`-module. A homogeneous `B`-linear map `ψ : M ⊗_A N → P`
corresponds to the homogeneous `A`-linear map `M → Hom_B(N, P)` that sends `x` to `y ↦ ψ (x ⊗ y)`.

## Main definitions

* `DifferentialGraded.Bimodule.tensorCompFunctorAdjunction`: the functor `- ⊗_A N` from
  differential graded `A`-modules to differential graded `B`-modules is left adjoint to
  `Hom_B(N, -)`.
* `DifferentialGraded.Bimodule.tensorHomotopyFunctorAdjunction`: the same for
  the functors between `K(A, d)` and `K(B, d)`.

## Main results

* `DifferentialGraded.Bimodule.exists_tensorHomComplexIso`: the complexes `Hom_B(M ⊗_A N, P)` and
  `Hom_A(M, Hom_B(N, P))` are isomorphic.

## References

* [Stacks Project, Tag 09LN](https://stacks.math.columbia.edu/tag/09LN)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

open DifferentialGradedModule

/-! ### Evaluation -/

section Evaluation

variable (N : Bimodule A B) (P : DifferentialGradedModule B)

/-- The evaluation `Hom_B(N, P) → (N → P)` on elements of degree `p`. -/
private def homEvalComponent (p : ℤ) :
    (homPresentation N P).module.grading p →ₗ[R] N.rightModule.M →ₗ[R] P.M :=
  (homogeneousMapSubmodule B N.rightModule P p).subtype.comp
    ((homPresentation N P).homogeneousEquiv p).toLinearMap

/-- The evaluation `Hom_B(N, P) → (N → P)`, `z ↦ (y ↦ z(y))`. -/
private def homEval : (homPresentation N P).module.M →ₗ[R] N.rightModule.M →ₗ[R] P.M :=
  (DirectSum.toModule R ℤ _ (homEvalComponent N P)).comp
    (DirectSum.decomposeLinearEquiv (homPresentation N P).module.grading).toLinearMap

/-- A linear map given by its components `f p` is `f p` on elements of degree `p`. -/
private theorem toModule_decompose_apply {C : DifferentialGradedAlgebra R}
    (X : DifferentialGradedModule C) {T : Type*} [AddCommMonoid T] [Module R T]
    (f : ∀ p, X.grading p →ₗ[R] T) (p : ℤ) (x : X.grading p) :
    (DirectSum.toModule R ℤ _ f) (DirectSum.decomposeLinearEquiv X.grading x) = f p x := by
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]

/-- The evaluation of an element `z` of degree `p` is the homogeneous map `z`. -/
private theorem homEval_apply (p : ℤ) (z : (homPresentation N P).module.grading p) :
    homEval N P z = ((homPresentation N P).homogeneousEquiv p z).1 :=
  toModule_decompose_apply _ (homEvalComponent N P) p z

/-- The evaluation of `z` is `B`-linear. -/
private theorem homEval_op_smul (z : (homPresentation N P).module.M) (y : N.rightModule.M)
    (b : B.A) :
    homEval N P z (MulOpposite.op b • y) = MulOpposite.op b • homEval N P z y := by
  induction z using DirectSum.Decomposition.inductionOn (homPresentation N P).module.grading with
  | zero => simp
  | @homogeneous p v =>
    rw [homEval_apply]
    exact ((homPresentation N P).homogeneousEquiv p v).2.2 b y
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw, smul_add]

/-- Elements of `Hom_B(N, P)` of the same degree with the same values are equal. -/
private theorem homEval_ext {m : ℤ} {z w : (homPresentation N P).module.M}
    (hz : z ∈ (homPresentation N P).module.grading m)
    (hw : w ∈ (homPresentation N P).module.grading m)
    (h : ∀ y : N.rightModule.M, homEval N P z y = homEval N P w y) : z = w :=
  congrArg Subtype.val (((homPresentation N P).homogeneousEquiv m).injective
    (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) (Subtype.ext
      ((homEval_apply N P m ⟨z, hz⟩).symm.trans
        ((LinearMap.ext h).trans (homEval_apply N P m ⟨w, hw⟩)))))

/-- The formula `(d z)(y) = d (z(y)) - (-1)^m z(d y)` for `z` of degree `m`. -/
private theorem homEval_d (m : ℤ) (z : (homPresentation N P).module.grading m)
    (y : N.rightModule.M) :
    homEval N P ((homPresentation N P).module.d z) y =
      P.d (homEval N P z y) - gradedSign R m • homEval N P z (N.rightModule.d y) := by
  refine (LinearMap.congr_fun (homEval_apply N P (m + 1)
    ((homPresentation N P).module.gradedDifferential m z)) y).trans ?_
  rw [homEval_apply]
  exact congrArg (·.1 y) ((homPresentation N P).map_d m z)

/-- The formula `(z a)(y) = z(a y)` for homogeneous elements. -/
private theorem homEval_op_smul_left (m n q : ℤ) (z : (homPresentation N P).module.grading m)
    (a : A.grading n) (y : N.rightModule.grading q) :
    homEval N P (MulOpposite.op (a : A.A) • (z : (homPresentation N P).module.M)) y =
      homEval N P z ((show N.rightModule.grading (q + n) from
        (N.leftAction.1.action n a).v q (q + n) (by lia) y) : N.rightModule.M) := by
  refine (LinearMap.congr_fun (homEval_apply N P (m + n) ⟨_, (homPresentation N P).module.smul_mem
    m n _ _ z.2 a.2⟩) y).trans ?_
  rw [homEval_apply]
  exact (homPresentation N P).map_smul m n q z a y

/-- The formula `(h ∘ z)(y) = h (z(y))` for a homomorphism `h : P ⟶ P'`. -/
private theorem homEval_map {P P' : DifferentialGradedModule B} (h : P ⟶ P')
    (z : (homPresentation N P).module.M) (y : N.rightModule.M) :
    homEval N P' (((homModuleFunctor A B N.rightModule N.leftAction).map h).toFun z) y =
      h.toFun (homEval N P z y) := by
  let T : (homPresentation N P).module.M →ₗ[R] (homPresentation N P').module.M :=
    ((homModuleFunctor A B N.rightModule N.leftAction).map h).toFun
  change homEval N P' (T z) y = _
  induction z using DirectSum.Decomposition.inductionOn (homPresentation N P).module.grading with
  | zero => simp
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | @homogeneous p v =>
    refine (congrArg (homEval N P' · y) (homPostcompHomogeneousMap_apply A B N.rightModule
      N.leftAction (homPresentation N P) (homPresentation N P') 0 p (cocycleOfHom B h).1 v)).trans
        ?_
    rw [homEval_apply, homEval_apply]
    exact LinearMap.congr_fun (congrArg Subtype.val (LinearEquiv.apply_symm_apply ..)) y

end Evaluation

section Curry

variable (N : Bimodule A B) (M : DifferentialGradedModule A) {P : DifferentialGradedModule B}

/-! ### From maps to `Hom_B(N, P)` to maps on `M ⊗_A N` -/

/-- The balanced map `(x, y) ↦ (φ x)(y)` of a homomorphism `φ : M ⟶ Hom_B(N, P)`. -/
private def balancedOfHom (φ : M ⟶ (homPresentation N P).module) : BalancedBilinearMap M N P where
  toLinearMap := (homEval N P).comp φ.toFun
  map_grading p q x y := by
    change homEval N P (φ.toFun (x : M.M)) (y : N.rightModule.M) ∈ P.grading (p + q)
    rw [add_comm p q, homEval_apply N P p ⟨_, φ.map_grading p x x.2⟩]
    exact ((homPresentation N P).homogeneousEquiv p _).2.1 q y y.2
  map_d p x y := by
    have h := homEval_d N P p ⟨_, φ.map_grading p x x.2⟩ y
    change P.d (homEval N P (φ.toFun x) y) = homEval N P (φ.toFun (M.d x)) y +
      (p.negOnePow : ℤ) • homEval N P (φ.toFun x) (N.rightModule.d y)
    rw [Hom.toFun_d_apply, h, ← Int.cast_smul_eq_zsmul R, intCast_negOnePow, sub_add_cancel]
  balance p q n x y a :=
    (congrArg (homEval N P · y) (φ.map_smul x (a : A.A))).trans
      (homEval_op_smul_left N P p n q ⟨_, φ.map_grading p x x.2⟩ a y)
  map_right x y b := homEval_op_smul N P (φ.toFun x) y b

/-- The homomorphism `M ⊗_A N ⟶ P`, `x ⊗ y ↦ (φ x)(y)`, of a homomorphism `φ : M ⟶ Hom_B(N, P)`. -/
private def tensorOfHom (φ : M ⟶ (homPresentation N P).module) : tensorObj N M ⟶ P :=
  ((tensorDGFunctor N).universal M P (balancedOfHom N M φ)).choose

private theorem tensorOfHom_pure (φ : M ⟶ (homPresentation N P).module) (x : M.M)
    (y : N.rightModule.M) :
    (tensorOfHom N M φ).toFun ((tensorPure N M).toLinearMap x y) = homEval N P (φ.toFun x) y :=
  ((tensorDGFunctor N).universal M P (balancedOfHom N M φ)).choose_spec.1 x y

/-- A homomorphism `φ : M ⟶ Hom_B(N, P)` gives a homomorphism `M ⊗_A N ⟶ P`, `x ⊗ y ↦ (φ x)(y)`. -/
theorem exists_tensorHomLift (φ : M ⟶ (homPresentation N P).module) :
    ∃ g : tensorObj N M ⟶ P, ∀ (p : ℤ) (x : M.grading p) (y : N.rightModule.M),
      g.toFun ((tensorPure N M).toLinearMap (x : M.M) y) =
        ((homPresentation N P).homogeneousEquiv p
          ⟨φ.toFun (x : M.M), φ.map_grading p (x : M.M) x.property⟩).1 y :=
  ⟨tensorOfHom N M φ, fun p x y ↦ (tensorOfHom_pure N M φ x y).trans
    (LinearMap.congr_fun (homEval_apply N P p ⟨_, φ.map_grading p x x.2⟩) y)⟩

/-- The homogeneous map `M ⊗_A N → P`, `x ⊗ y ↦ (f x)(y)`, of a homogeneous map
`f : M → Hom_B(N, P)`. -/
private def tensorHomUncurry (n : ℤ) (f : HomogeneousMap A M (homPresentation N P).module n) :
    HomogeneousMap B (tensorObj N M) P n :=
  homogeneousMapComp B (zero_add n)
    (cocycleOfHom B (tensorOfHom N (homPresentation N P).module (𝟙 (homPresentation N P).module))).1
    ((tensorDGFunctor N).functor.map f)

private theorem tensorHomUncurry_pure (n : ℤ)
    (f : HomogeneousMap A M (homPresentation N P).module n) (x : M.M) (y : N.rightModule.M) :
    (tensorHomUncurry N M n f).1 ((tensorPure N M).toLinearMap x y) = homEval N P (f.1 x) y :=
  (congrArg (tensorOfHom N (homPresentation N P).module (𝟙 (homPresentation N P).module)).toFun
    ((tensorDGFunctor N).map_pure f x y)).trans (tensorOfHom_pure N _ (𝟙 _) (f.1 x) y)

/-! ### From maps on `M ⊗_A N` to maps to `Hom_B(N, P)` -/

variable (n : ℤ) (ψ : HomogeneousMap B (tensorObj N M) P n)

/-- The homogeneous map `N → P`, `y ↦ ψ (x ⊗ y)`, for `x` of degree `p`. -/
private def pureHomogeneous (p : ℤ) : M.grading p →ₗ[R] HomogeneousMap B N.rightModule P (p + n)
    where
  toFun x := ⟨ψ.1.comp ((tensorPure N M).toLinearMap (x : M.M)), fun i y hy ↦ by
      have h := ψ.2.1 (p + i) _ ((tensorPure N M).map_grading p i x ⟨y, hy⟩)
      rwa [show p + i + n = i + (p + n) by ring] at h,
    fun b y ↦ (congrArg ψ.1 ((tensorPure N M).map_right (x : M.M) y b)).trans (ψ.2.2 b _)⟩
  map_add' x y := Subtype.ext (LinearMap.ext fun z ↦ by simp)
  map_smul' r x := Subtype.ext (LinearMap.ext fun z ↦ by simp)

/-- The linear map `M → Hom_B(N, P)`, `x ↦ (y ↦ ψ (x ⊗ y))`. -/
private def curryLinear : M.M →ₗ[R] (homPresentation N P).module.M :=
  (DirectSum.toModule R ℤ _ fun p ↦ ((homPresentation N P).module.grading (p + n)).subtype.comp
    (((homPresentation N P).homogeneousEquiv (p + n)).symm.toLinearMap.comp
      (pureHomogeneous N M n ψ p))).comp (DirectSum.decomposeLinearEquiv M.grading).toLinearMap

private theorem curryLinear_apply (p : ℤ) (x : M.grading p) :
    curryLinear N M n ψ x = (((homPresentation N P).homogeneousEquiv (p + n)).symm
      (pureHomogeneous N M n ψ p x) : (homPresentation N P).module.M) :=
  toModule_decompose_apply M _ p x

private theorem curryLinear_mem (p : ℤ) (x : M.grading p) :
    curryLinear N M n ψ x ∈ (homPresentation N P).module.grading (p + n) :=
  curryLinear_apply N M n ψ p x ▸ Subtype.property _

private theorem homEval_curryLinear (x : M.M) (y : N.rightModule.M) :
    homEval N P (curryLinear N M n ψ x) y = ψ.1 ((tensorPure N M).toLinearMap x y) := by
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | @homogeneous p x =>
    rw [curryLinear_apply, homEval_apply]
    exact LinearMap.congr_fun (congrArg Subtype.val (LinearEquiv.apply_symm_apply ..)) y

/-- A linear map between right differential graded `A`-modules that commutes with the action of
homogeneous elements of `A` on homogeneous elements commutes with the whole action. -/
private theorem op_smul_of_homogeneous {X Y : DifferentialGradedModule A} (L : X.M →ₗ[R] Y.M)
    (h : ∀ (p m : ℤ) (x : X.M), x ∈ X.grading p → ∀ a : A.A, a ∈ A.grading m →
      L (MulOpposite.op a • x) = MulOpposite.op a • L x)
    (a : A.A) (x : X.M) : L (MulOpposite.op a • x) = MulOpposite.op a • L x := by
  induction x using DirectSum.Decomposition.inductionOn X.grading with
  | zero => simp
  | @homogeneous p x =>
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | @homogeneous m a => exact h p m (x : X.M) x.property (a : A.A) a.property
    | add a b hb hc =>
      simpa only [MulOpposite.op_add, add_smul, map_add] using congrArg₂ (· + ·) hb hc
  | add x y hx hy => simpa only [map_add, smul_add] using congrArg₂ (· + ·) hx hy

/-- Linear maps `M → Hom_B(N, P)` that raise degrees by `n` are equal if `(L x)(y) = (L' x)(y)` for
all `x` and `y`. -/
private theorem linearMap_ext_of_homEval {n : ℤ} {L L' : M.M →ₗ[R] (homPresentation N P).module.M}
    (hL : ∀ p (x : M.grading p), L x ∈ (homPresentation N P).module.grading (p + n))
    (hL' : ∀ p (x : M.grading p), L' x ∈ (homPresentation N P).module.grading (p + n))
    (h : ∀ x y, homEval N P (L x) y = homEval N P (L' x) y) : L = L' := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp
  | add x z hx hz => simp only [map_add, hx, hz]
  | @homogeneous p x => exact homEval_ext N P (hL p x) (hL' p x) (h x)

private theorem curryLinear_op_smul (a : A.A) (x : M.M) :
    curryLinear N M n ψ (MulOpposite.op a • x) = MulOpposite.op a • curryLinear N M n ψ x := by
  refine op_smul_of_homogeneous _ (fun p m x hx a ha ↦ ?_) a x
  have hl := curryLinear_mem N M n ψ (p + m) ⟨_, M.smul_mem p m x a hx ha⟩
  rw [add_right_comm] at hl
  refine homEval_ext N P hl ((homPresentation N P).module.smul_mem (p + n) m _ a
    (curryLinear_mem N M n ψ p ⟨x, hx⟩) ha) fun y ↦ ?_
  induction y using DirectSum.Decomposition.inductionOn N.rightModule.grading with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | @homogeneous q y =>
    rw [homEval_op_smul_left N P (p + n) m q ⟨_, curryLinear_mem N M n ψ p ⟨x, hx⟩⟩ ⟨a, ha⟩ y,
      homEval_curryLinear, homEval_curryLinear]
    exact congrArg ψ.1 ((tensorPure N M).balance p q m ⟨x, hx⟩ y ⟨a, ha⟩)

/-- The isomorphism from the homogeneous maps `M ⊗_A N → P` of degree `n` to the homogeneous maps
`M → Hom_B(N, P)` of degree `n`. -/
private def tensorHomIso : HomogeneousMap B (tensorObj N M) P n ≃ₗ[R]
    HomogeneousMap A M (homPresentation N P).module n where
  toFun ψ := ⟨curryLinear N M n ψ, fun i x hx ↦ curryLinear_mem N M n ψ i ⟨x, hx⟩,
    curryLinear_op_smul N M n ψ⟩
  map_add' ψ φ := Subtype.ext (linearMap_ext_of_homEval N M (curryLinear_mem N M n (ψ + φ))
    (fun p x ↦ add_mem (curryLinear_mem N M n ψ p x) (curryLinear_mem N M n φ p x)) fun x y ↦ by
      simp only [LinearMap.add_apply, map_add, homEval_curryLinear, Submodule.coe_add])
  map_smul' r ψ := Subtype.ext (linearMap_ext_of_homEval N M (curryLinear_mem N M n (r • ψ))
    (fun p x ↦ Submodule.smul_mem _ r (curryLinear_mem N M n ψ p x)) fun x y ↦ by
      simp only [LinearMap.smul_apply, map_smul, homEval_curryLinear, Submodule.coe_smul,
        RingHom.id_apply])
  invFun := tensorHomUncurry N M n
  left_inv ψ := Subtype.ext (tensorObj_linearMap_ext N M _ _ fun x y ↦
    (tensorHomUncurry_pure N M n _ x y).trans (homEval_curryLinear N M n ψ x y))
  right_inv f := Subtype.ext (linearMap_ext_of_homEval N M (curryLinear_mem N M n _)
    (fun p x ↦ f.2.1 p x x.2) fun x y ↦
      (homEval_curryLinear N M n _ x y).trans (tensorHomUncurry_pure N M n f x y))

private theorem tensorHomIso_differential :
    tensorHomIso N M (n + 1) (homogeneousMapDifferential B ψ) =
      homogeneousMapDifferential A (tensorHomIso N M n ψ) := by
  refine Subtype.ext (linearMap_ext_of_homEval N M (curryLinear_mem N M _ _)
    (fun p x ↦ (homogeneousMapDifferential A (tensorHomIso N M n ψ)).2.1 p x x.2) fun x y ↦ ?_)
  refine (homEval_curryLinear N M (n + 1) _ x y).trans ?_
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | @homogeneous p x =>
    have hpd := (tensorPure N M).map_d p x y
    change P.d (ψ.1 _) - gradedSign R n • ψ.1 ((tensorObj N M).d _) =
      homEval N P ((homPresentation N P).module.d (curryLinear N M n ψ x) -
        gradedSign R n • curryLinear N M n ψ (M.d x)) y
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      homEval_d N P (p + n) ⟨_, curryLinear_mem N M n ψ p x⟩ y, homEval_curryLinear,
      homEval_curryLinear, homEval_curryLinear, hpd, map_add, map_zsmul,
      ← Int.cast_smul_eq_zsmul R, intCast_negOnePow, smul_add, smul_smul, gradedSign_add p n,
      mul_comm (gradedSign R p)]
    abel

/-- The complexes `Hom_B(M ⊗_A N, P)` and `Hom_A(M, Hom_B(N, P))` are isomorphic: a homogeneous map
`ψ` corresponds to the map that sends `x` to `y ↦ ψ (x ⊗ y)`. -/
@[stacks 09LN "the differential graded case in every degree, as an isomorphism of Hom complexes"]
theorem exists_tensorHomComplexIso (N : Bimodule A B) (M : DifferentialGradedModule A)
    (P : DifferentialGradedModule B) :
    ∃ e : ∀ n : ℤ, HomogeneousMap B (tensorObj N M) P n ≃ₗ[R]
        HomogeneousMap A M (homPresentation N P).module n,
      (∀ (n p : ℤ) (ψ : HomogeneousMap B (tensorObj N M) P n) (x : M.M)
          (hx : x ∈ M.grading p) (y : N.rightModule.M),
        ((homPresentation N P).homogeneousEquiv (p + n)
            ⟨(e n ψ).1 x, (e n ψ).2.1 p x hx⟩).1 y =
          ψ.1 (((tensorDGFunctor N).pure M).toLinearMap x y)) ∧
        ∀ (n : ℤ) (ψ : HomogeneousMap B (tensorObj N M) P n),
          e (n + 1) (homogeneousMapDifferential B ψ) =
            homogeneousMapDifferential A (e n ψ) :=
  ⟨tensorHomIso N M, fun n p ψ x hx y ↦ (LinearMap.congr_fun (homEval_apply N P (p + n)
    ⟨_, curryLinear_mem N M n ψ p ⟨x, hx⟩⟩) y).symm.trans (homEval_curryLinear N M n ψ x y),
    tensorHomIso_differential N M⟩

/-! ### The adjunctions -/

/-- The homomorphism `M ⟶ Hom_B(N, P)`, `x ↦ (y ↦ g (x ⊗ y))`, of a homomorphism `g : M ⊗_A N ⟶ P`.
-/
private def homOfTensor (g : tensorObj N M ⟶ P) : M ⟶ (homPresentation N P).module where
  toFun := curryLinear N M 0 (cocycleOfHom B g).1
  map_smul x a := curryLinear_op_smul N M 0 _ a x
  map_grading p x hx := by simpa using curryLinear_mem N M 0 (cocycleOfHom B g).1 p ⟨x, hx⟩
  map_d := by
    have h := tensorHomIso_differential N M 0 (cocycleOfHom B g).1
    rw [show homogeneousMapDifferential B (cocycleOfHom B g).1 = 0 from (cocycleOfHom B g).2,
      map_zero] at h
    have h' := (congrArg Subtype.val h).symm
    rw [homogeneousMapDifferential_val, gradedSign_zero, one_smul] at h'
    exact (sub_eq_zero.1 h').symm

/-- The bijection between homomorphisms `M ⊗_A N ⟶ P` and homomorphisms `M ⟶ Hom_B(N, P)`. -/
private def tensorHomEquivAux (P : DifferentialGradedModule B) :
    (tensorObj N M ⟶ P) ≃ (M ⟶ (homPresentation N P).module) where
  toFun := homOfTensor N M
  invFun := tensorOfHom N M
  left_inv g := tensorObj_hom_ext N M _ _ fun x y ↦
    (tensorOfHom_pure N M _ x y).trans (homEval_curryLinear N M 0 _ x y)
  right_inv φ := DifferentialGradedModule.Hom.ext (linearMap_ext_of_homEval N M (n := 0)
    (curryLinear_mem N M 0 (cocycleOfHom B (tensorOfHom N M φ)).1)
    (fun p x ↦ by simpa using φ.map_grading p x x.2) fun x y ↦
      (homEval_curryLinear N M 0 _ x y).trans (tensorOfHom_pure N M φ x y))

end Curry

/-- The functor `- ⊗_A N` from differential graded `A`-modules to differential graded `B`-modules is
left adjoint to `Hom_B(N, -)`. -/
@[stacks 09LN "the differential graded case in degree zero", no_expose]
def tensorCompFunctorAdjunction (N : Bimodule A B) :
    tensorCompFunctor N ⊣ homModuleFunctor A B N.rightModule N.leftAction :=
  Adjunction.mkOfHomEquiv
    { homEquiv := tensorHomEquivAux N
      homEquiv_naturality_left_symm := fun {X' X _} f φ ↦ tensorObj_hom_ext N X' _ _ fun x y ↦
        (tensorOfHom_pure N X' (f ≫ φ) x y).trans ((congrArg (tensorOfHom N X φ).toFun
          (tensorCompFunctor_map_pure N f x y)).trans (tensorOfHom_pure N X φ _ y)).symm
      homEquiv_naturality_right := fun {X Y Y'} f g ↦ (tensorHomEquivAux N X Y').symm.injective
        (tensorObj_hom_ext N X _ _ fun x y ↦ by
          refine (congrArg (fun h : tensorObj N X ⟶ Y' ↦ h.toFun ((tensorPure N X).toLinearMap x y))
            ((tensorHomEquivAux N X Y').symm_apply_apply (f ≫ g))).trans ?_
          exact ((tensorOfHom_pure N X (homOfTensor N X f ≫
            (homModuleFunctor A B N.rightModule N.leftAction).map g) x y).trans
              ((homEval_map N g _ y).trans
            (congrArg g.toFun (homEval_curryLinear N X 0 _ x y)))).symm) }

/-- The functor `- ⊗_A N : K(A, d) ⥤ K(B, d)` is left adjoint to `Hom_B(N, -)`. -/
@[stacks 09LN "the differential graded case in degree zero, on the homotopy categories",
  sga "5 IIIB 5.2" "partial"]
def tensorHomotopyFunctorAdjunction (N : Bimodule A B) :
    tensorHomotopyFunctor N ⊣ homHomotopyCategoryFunctor A B N.rightModule N.leftAction :=
  CategoryTheory.Quotient.adjunctionOfSquares (homotopyRel A) (homotopyRel B)
    (tensorCompFunctorAdjunction N) (tensorCompFunctorQuotientIso N)
    (homHomotopyDescent N.rightModule N.leftAction).symm

end DifferentialGraded.Bimodule
