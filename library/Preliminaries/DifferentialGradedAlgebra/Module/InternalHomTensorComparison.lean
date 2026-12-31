/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomTensorComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorTriangulated
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomBimodule
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomPrecompositionFunctor
public import Preliminaries.Tags.StacksAttribute

/-!
# The homomorphism `N ⊗_B S ⟶ Hom^•_B(T, N)`

Let `(A, d)` and `(B, d)` be differential graded algebras, `T` a differential graded
`(A, B)`-bimodule and `S = Hom^•_B(T, B)`, a differential graded `(B, A)`-bimodule. For a right
differential graded `B`-module `N` there is a homomorphism `c_N : N ⊗_B S ⟶ Hom^•_B(T, N)`,
`y ⊗ f ↦ (t ↦ y · f t)`, natural in `N`. It induces natural transformations on the homotopy
categories.

## Main definitions

* `DifferentialGraded.Bimodule.evalHom`: the homomorphism `c_N`
* `DifferentialGraded.Bimodule.evalModuleNatTrans`: the natural transformation of functors on
  differential graded modules
* `DifferentialGraded.Bimodule.evalHomotopyNatTrans`: the same on the homotopy categories
* `DifferentialGraded.Bimodule.evalToDerivedCategoryNatTrans`: the same with values in `D(A, d)`

## References

* [Stacks Project, Tag 0BZ0](https://stacks.math.columbia.edu/tag/0BZ0)
* [Stacks Project, Tag 09LC](https://stacks.math.columbia.edu/tag/09LC)
-/
@[expose] public noncomputable section

open CategoryTheory CochainComplex.HomComplex DifferentialGradedModule

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, u} R}

/-- For a homogeneous `y ∈ N^q` and a homogeneous `f ∈ S^p`, where `S = Hom^•_B(T, B)`, the
degree-`q + p` homogeneous right-`B`-linear map `T → N` given by `t ↦ y · f t`. -/
def evalPair (T : Bimodule A B) {N : DifferentialGradedModule.{u, u, u} B} {q p : ℤ}
    (y : N.grading q) (f : (homDualModule T).grading p) :
    HomogeneousMap B T.rightModule N (q + p) :=
  homogeneousMapComp B (rfl : q + p = q + p) (regularHomogeneousMapₗ N q y)
    ((homDualPresentation T).homogeneousEquiv p f)

/-- The map `evalPair` sends `t` to `y · f t`. -/
theorem evalPair_apply (T : Bimodule A B) {N : DifferentialGradedModule.{u, u, u} B} {q p : ℤ}
    (y : N.grading q) (f : (homDualModule T).grading p) (t : T.rightModule.M) :
    (evalPair T y f).1 t =
      MulOpposite.op ((((homDualPresentation T).homogeneousEquiv p) f).1 t) • (y : N.M) := rfl

/-- The map `t ↦ y · f t` is additive in `f`. -/
theorem evalPair_add_right (T : Bimodule A B) {N : DifferentialGradedModule.{u, u, u} B}
    {q p : ℤ} (y : N.grading q) (f g : (homDualModule T).grading p) :
    evalPair T y (f + g) = evalPair T y f + evalPair T y g := by
  have ht : ∀ t : T.rightModule.M,
      ((((homDualPresentation T).homogeneousEquiv p) (f + g)).1 t : B.A) =
        (((homDualPresentation T).homogeneousEquiv p) f).1 t +
          (((homDualPresentation T).homogeneousEquiv p) g).1 t := fun t ↦
    congrArg (fun z : HomogeneousMap B T.rightModule (regularModule B) p ↦ z.1 t)
      (((homDualPresentation T).homogeneousEquiv p).map_add f g)
  refine Subtype.ext (LinearMap.ext fun t ↦ ?_)
  change MulOpposite.op ((((homDualPresentation T).homogeneousEquiv p) (f + g)).1 t) •
      (y : N.M) =
    MulOpposite.op ((((homDualPresentation T).homogeneousEquiv p) f).1 t) • (y : N.M) +
      MulOpposite.op ((((homDualPresentation T).homogeneousEquiv p) g).1 t) • (y : N.M)
  rw [ht t, MulOpposite.op_add, add_smul]

/-- The map `t ↦ y · f t` is `R`-linear in `f`. -/
theorem evalPair_smul_right (T : Bimodule A B) {N : DifferentialGradedModule.{u, u, u} B}
    {q p : ℤ} (r : R) (y : N.grading q) (f : (homDualModule T).grading p) :
    evalPair T y (r • f) = r • evalPair T y f := by
  have ht : ∀ t : T.rightModule.M,
      ((((homDualPresentation T).homogeneousEquiv p) (r • f)).1 t : B.A) =
        r • (((homDualPresentation T).homogeneousEquiv p) f).1 t := fun t ↦
    congrArg (fun z : HomogeneousMap B T.rightModule (regularModule B) p ↦ z.1 t)
      (((homDualPresentation T).homogeneousEquiv p).map_smul r f)
  refine Subtype.ext (LinearMap.ext fun t ↦ ?_)
  change MulOpposite.op ((((homDualPresentation T).homogeneousEquiv p) (r • f)).1 t) •
      (y : N.M) =
    r • MulOpposite.op ((((homDualPresentation T).homogeneousEquiv p) f).1 t) • (y : N.M)
  rw [ht t, MulOpposite.op_smul, smul_assoc]

/-- The map `t ↦ y · f t` is additive in `y`. -/
theorem evalPair_add_left (T : Bimodule A B) {N : DifferentialGradedModule.{u, u, u} B}
    {q p : ℤ} (y z : N.grading q) (f : (homDualModule T).grading p) :
    evalPair T (y + z) f = evalPair T y f + evalPair T z f := by
  refine Subtype.ext (LinearMap.ext fun t ↦ ?_)
  change MulOpposite.op ((((homDualPresentation T).homogeneousEquiv p) f).1 t) •
      ((y : N.M) + (z : N.M)) =
    MulOpposite.op ((((homDualPresentation T).homogeneousEquiv p) f).1 t) • (y : N.M) +
      MulOpposite.op ((((homDualPresentation T).homogeneousEquiv p) f).1 t) • (z : N.M)
  rw [smul_add]

/-- The map `t ↦ y · f t` is `R`-linear in `y`. -/
theorem evalPair_smul_left (T : Bimodule A B) {N : DifferentialGradedModule.{u, u, u} B}
    {q p : ℤ} (r : R) (y : N.grading q) (f : (homDualModule T).grading p) :
    evalPair T (r • y) f = r • evalPair T y f := by
  refine Subtype.ext (LinearMap.ext fun t ↦ ?_)
  change MulOpposite.op ((((homDualPresentation T).homogeneousEquiv p) f).1 t) •
      (r • (y : N.M)) =
    r • MulOpposite.op ((((homDualPresentation T).homogeneousEquiv p) f).1 t) • (y : N.M)
  exact smul_comm _ r _

/-- The comparison on a pair of homogeneous pieces, as an `R`-bilinear map. -/
def evalPieceₗ (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B) (q p : ℤ) :
    N.grading q →ₗ[R] (homDualModule T).grading p →ₗ[R] (homPresentation T N).module.M where
  toFun y :=
    { toFun := fun f ↦
        ((((homPresentation T N).homogeneousEquiv (q + p)).symm (evalPair T y f)) :
          (homPresentation T N).module.M)
      map_add' := fun f g ↦ by
        rw [evalPair_add_right]
        exact congrArg Subtype.val (map_add _ _ _)
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply, evalPair_smul_right]
        exact congrArg Subtype.val (map_smul _ r _) }
  map_add' y z := by
    refine LinearMap.ext fun f ↦ ?_
    change ((((homPresentation T N).homogeneousEquiv (q + p)).symm (evalPair T (y + z) f)) :
      (homPresentation T N).module.M) = _
    rw [evalPair_add_left]
    exact congrArg Subtype.val (map_add _ _ _)
  map_smul' r y := by
    refine LinearMap.ext fun f ↦ ?_
    change ((((homPresentation T N).homogeneousEquiv (q + p)).symm (evalPair T (r • y) f)) :
      (homPresentation T N).module.M) = _
    rw [evalPair_smul_left]
    exact congrArg Subtype.val (map_smul _ r _)

/-- The comparison out of the whole of `S = Hom^•_B(T, B)`, for a homogeneous element of `N`. -/
def evalRowFun (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B) {q : ℤ}
    (y : N.grading q) : (homDualModule T).M →ₗ[R] (homPresentation T N).module.M :=
  (DirectSum.toModule R ℤ (homPresentation T N).module.M
    fun p ↦ evalPieceₗ T N q p y).comp
    (DirectSum.decomposeLinearEquiv (homDualModule T).grading).toLinearMap

/-- The map `evalRowFun` on homogeneous elements of `S`. -/
theorem evalRowFun_apply (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B)
    {q p : ℤ} (y : N.grading q) (f : (homDualModule T).grading p) :
    evalRowFun T N y (f : (homDualModule T).M) = evalPieceₗ T N q p y f := by
  change (DirectSum.toModule R ℤ (homPresentation T N).module.M
      fun i ↦ evalPieceₗ T N q i y)
      ((DirectSum.decomposeLinearEquiv (homDualModule T).grading) (f : (homDualModule T).M)) = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]

/-- The map `evalRowFun` as an `R`-linear map in the element of `N`. -/
def evalRowₗ (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B) (q : ℤ) :
    N.grading q →ₗ[R] ((homDualModule T).M →ₗ[R] (homPresentation T N).module.M) where
  toFun y := evalRowFun T N y
  map_add' y z := by
    refine LinearMap.ext fun w ↦ ?_
    induction w using DirectSum.Decomposition.inductionOn (homDualModule T).grading with
    | zero => simp
    | @homogeneous p f =>
      rw [LinearMap.add_apply, evalRowFun_apply, evalRowFun_apply, evalRowFun_apply,
        (evalPieceₗ T N q p).map_add y z, LinearMap.add_apply]
    | add w₁ w₂ h₁ h₂ =>
      rw [map_add, h₁, h₂]
      simp only [LinearMap.add_apply, map_add]
  map_smul' r y := by
    refine LinearMap.ext fun w ↦ ?_
    induction w using DirectSum.Decomposition.inductionOn (homDualModule T).grading with
    | zero => simp
    | @homogeneous p f =>
      rw [LinearMap.smul_apply, RingHom.id_apply, evalRowFun_apply, evalRowFun_apply,
        (evalPieceₗ T N q p).map_smul r y, LinearMap.smul_apply]
    | add w₁ w₂ h₁ h₂ =>
      rw [map_add, h₁, h₂]
      simp only [LinearMap.smul_apply, RingHom.id_apply, map_add]

/-- The map `evalRowₗ` on homogeneous elements of `S`. -/
theorem evalRowₗ_apply (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B) (q p : ℤ)
    (y : N.grading q) (f : (homDualModule T).grading p) :
    evalRowₗ T N q y (f : (homDualModule T).M) =
      ((((homPresentation T N).homogeneousEquiv (q + p)).symm (evalPair T y f)) :
        (homPresentation T N).module.M) :=
  evalRowFun_apply T N y f

/-- The comparison `N ⊗_B S → Hom^•_B(T, N)`, as an `R`-bilinear map `N × S → Hom^•_B(T, N)`:
on homogeneous elements it is `(y, f) ↦ (t ↦ y · f t)`. -/
def evalTotal (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B) :
    N.M →ₗ[R] (homDualModule T).M →ₗ[R] (homPresentation T N).module.M :=
  (DirectSum.toModule R ℤ ((homDualModule T).M →ₗ[R] (homPresentation T N).module.M)
    fun q ↦ evalRowₗ T N q).comp
    (DirectSum.decomposeLinearEquiv N.grading).toLinearMap

/-- The pairing on homogeneous `y ∈ N^q` and `f ∈ S^p` is the element of `Hom^•_B(T, N)` of
degree `q + p` corresponding to `t ↦ y · f t`. -/
theorem evalTotal_apply (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B) (q p : ℤ)
    (y : N.grading q) (f : (homDualModule T).grading p) :
    evalTotal T N (y : N.M) (f : (homDualModule T).M) =
      ((((homPresentation T N).homogeneousEquiv (q + p)).symm (evalPair T y f)) :
        (homPresentation T N).module.M) := by
  have h : evalTotal T N (y : N.M) = evalRowₗ T N q y := by
    change (DirectSum.toModule R ℤ _ fun i ↦ evalRowₗ T N i)
      ((DirectSum.decomposeLinearEquiv N.grading) (y : N.M)) = _
    rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]
  rw [h, evalRowₗ_apply]

/-- The value of the comparison on homogeneous elements, as an element of a graded piece. -/
def evalGraded (T : Bimodule A B) {N : DifferentialGradedModule.{u, u, u} B} {q p : ℤ}
    (y : N.grading q) (f : (homDualModule T).grading p) :
    (homPresentation T N).module.grading (q + p) :=
  ((homPresentation T N).homogeneousEquiv (q + p)).symm (evalPair T y f)

/-- The pairing on homogeneous elements is `evalGraded`. -/
theorem evalTotal_eq_evalGraded (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B)
    {q p : ℤ} (y : N.grading q) (f : (homDualModule T).grading p) :
    evalTotal T N (y : N.M) (f : (homDualModule T).M) =
      (evalGraded T y f : (homPresentation T N).module.M) :=
  evalTotal_apply T N q p y f

/-- The homogeneous map `T → N` attached to `evalGraded` is `evalPair`. -/
theorem homogeneousEquiv_evalGraded (T : Bimodule A B)
    {N : DifferentialGradedModule.{u, u, u} B} {q p : ℤ} (y : N.grading q)
    (f : (homDualModule T).grading p) :
    ((homPresentation T N).homogeneousEquiv (q + p)) (evalGraded T y f) = evalPair T y f :=
  LinearEquiv.apply_symm_apply _ _

/-- The homogeneous map `T → N` attached to `evalGraded` sends `t` to `y · f t`. -/
private theorem homogeneousEquiv_evalGraded_apply (T : Bimodule A B)
    {N : DifferentialGradedModule.{u, u, u} B} {q p : ℤ} (y : N.grading q)
    (f : (homDualModule T).grading p) (t : T.rightModule.M) :
    ((((homPresentation T N).homogeneousEquiv (q + p)) (evalGraded T y f)).1 t : N.M) =
      MulOpposite.op ((((homDualPresentation T).homogeneousEquiv p) f).1 t) • (y : N.M) :=
  (congrArg (fun z : HomogeneousMap B T.rightModule N (q + p) ↦ z.1 t)
    (homogeneousEquiv_evalGraded T y f)).trans (evalPair_apply T y f t)

/-- The pairing adds degrees. -/
theorem evalTotal_mem (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B) (q p : ℤ)
    (y : N.grading q) (f : (homDualModule T).grading p) :
    evalTotal T N (y : N.M) (f : (homDualModule T).M) ∈
      (homPresentation T N).module.grading (q + p) := by
  rw [evalTotal_eq_evalGraded]
  exact (evalGraded T y f).property

/-- The pairing is right `A`-linear in the second variable, on homogeneous elements. -/
theorem evalTotal_op_smul_graded (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B)
    (q p m : ℤ) (y : N.grading q) (f : (homDualModule T).grading p) (a : A.grading m) :
    evalTotal T N (y : N.M) (MulOpposite.op (a : A.A) • (f : (homDualModule T).M)) =
      MulOpposite.op (a : A.A) • evalTotal T N (y : N.M) (f : (homDualModule T).M) := by
  rw [evalTotal_eq_evalGraded T N y
      (⟨MulOpposite.op (a : A.A) • (f : (homDualModule T).M),
        (homDualModule T).smul_mem p m (f : (homDualModule T).M) (a : A.A)
          f.property a.property⟩ : (homDualModule T).grading (p + m)),
    evalTotal_eq_evalGraded]
  refine (homPresentation T N).coe_eq_of_homogeneousEquiv (show q + (p + m) = q + p + m by lia) _
    (⟨MulOpposite.op (a : A.A) • (evalGraded T y f : (homPresentation T N).module.M),
      (homPresentation T N).module.smul_mem (q + p) m
        (evalGraded T y f : (homPresentation T N).module.M) (a : A.A)
        (evalGraded T y f).property a.property⟩ :
      (homPresentation T N).module.grading (q + p + m)) ?_
  intro k t
  refine Eq.trans ?_ ((homPresentation T N).map_smul (q + p) m k (evalGraded T y f) a t).symm
  rw [homogeneousEquiv_evalGraded_apply, homogeneousEquiv_evalGraded_apply]
  exact congrArg (fun c : B.A ↦ MulOpposite.op c • (y : N.M))
    ((homDualPresentation T).map_smul p m k f a t)

/-- The pairing is balanced over `B`, on homogeneous elements. -/
theorem evalTotal_balance_graded (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B)
    (q p n : ℤ) (y : N.grading q) (f : (homDualModule T).grading p) (b : B.grading n) :
    evalTotal T N (MulOpposite.op (b : B.A) • (y : N.M)) (f : (homDualModule T).M) =
      evalTotal T N (y : N.M) ((homDualSmul T b f : (homDualModule T).M)) := by
  rw [evalTotal_eq_evalGraded T N
      (⟨MulOpposite.op (b : B.A) • (y : N.M),
        N.smul_mem q n (y : N.M) (b : B.A) y.property b.property⟩ : N.grading (q + n)) f,
    evalTotal_eq_evalGraded T N y (homDualSmul T b f)]
  refine (homPresentation T N).coe_eq_of_homogeneousEquiv (show q + n + p = q + (p + n) by lia)
    _ _ ?_
  intro k t
  rw [homogeneousEquiv_evalGraded_apply, homogeneousEquiv_evalGraded_apply,
    homDualBimodule_action_apply T n p k b f t]
  change MulOpposite.op ((((homDualPresentation T).homogeneousEquiv p) f).1
      (t : T.rightModule.M)) • (MulOpposite.op (b : B.A) • (y : N.M)) = _
  rw [smul_smul, ← MulOpposite.op_mul]

/-- The pairing satisfies the graded Leibniz rule on homogeneous elements. -/
theorem evalTotal_d_graded (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B)
    (q p : ℤ) (x : N.grading q) (f : (homDualModule T).grading p) :
    (homPresentation T N).module.d (evalTotal T N (x : N.M) (f : (homDualModule T).M)) =
      evalTotal T N (N.d (x : N.M)) (f : (homDualModule T).M) +
        (q.negOnePow : ℤ) •
          evalTotal T N (x : N.M) ((homDualModule T).d (f : (homDualModule T).M)) := by
  let H := homPresentation T N
  let φ (t : T.rightModule.M) : B.A := ((homDualPresentation T).homogeneousEquiv p f).1 t
  have hx : N.d x = N.gradedDifferential q x := rfl
  have hf : (homDualModule T).d f = (homDualModule T).gradedDifferential p f := rfl
  rw [hx, hf, evalTotal_apply, evalTotal_apply, evalTotal_apply, H.d_homogeneousEquiv_symm,
    H.coe_homogeneousEquiv_symm_congr (show q + 1 + p = q + p + 1 by lia) _
      (homogeneousMapCongr (by lia) (evalPair T (N.gradedDifferential q x) f)) rfl,
    H.coe_homogeneousEquiv_symm_congr (show q + (p + 1) = q + p + 1 by lia) _
      (homogeneousMapCongr (by lia) (evalPair T x ((homDualModule T).gradedDifferential p f))) rfl]
  refine .trans (congrArg (fun z ↦ ((H.homogeneousEquiv _).symm z : H.module.M))
    (a₂ := _ + (q.negOnePow : ℤ) • _) (homogeneousMap_ext fun k t ↦ ?_))
    (congrArg Subtype.val ((map_add _ _ _).trans (congrArg _ (map_zsmul _ _ _))))
  change N.d (MulOpposite.op (φ t) • x.1) - DifferentialGraded.gradedSign R (q + p) •
      (MulOpposite.op (φ (T.rightModule.d t)) • x.1) =
    MulOpposite.op (φ t) • N.d x.1 + (q.negOnePow : ℤ) • (MulOpposite.op
      (((homDualPresentation T).homogeneousEquiv (p + 1)
        ((homDualModule T).gradedDifferential p f)).1 t : B.A) • x.1)
  have hd : ((homDualPresentation T).homogeneousEquiv (p + 1)
      ((homDualModule T).gradedDifferential p f)).1 t =
      B.d (φ t) - DifferentialGraded.gradedSign R p • φ (T.rightModule.d t) :=
    LinearMap.congr_fun (congrArg Subtype.val ((homDualPresentation T).map_d p f)) t.1
  rw [hd, N.leibniz_apply q x.1 x.2 (φ t), MulOpposite.op_sub, sub_smul, smul_sub,
    MulOpposite.op_smul, smul_assoc, ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R,
    DifferentialGraded.intCast_negOnePow, smul_smul, DifferentialGraded.gradedSign_add]
  abel

/-- The pairing satisfies the graded Leibniz rule. -/
theorem evalTotal_d (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B) (q : ℤ)
    (x : N.grading q) (y : (homDualModule T).M) :
    (homPresentation T N).module.d (evalTotal T N (x : N.M) y) =
      evalTotal T N (N.d (x : N.M)) y +
        (q.negOnePow : ℤ) • evalTotal T N (x : N.M) ((homDualModule T).d y) := by
  induction y using DirectSum.Decomposition.inductionOn (homDualModule T).grading with
  | zero => simp
  | @homogeneous p f => exact evalTotal_d_graded T N q p x f
  | add y z hy hz =>
    simp only [map_add, hy, hz, smul_add]
    abel

/-- The pairing is right `A`-linear in the second variable. -/
theorem evalTotal_op_smul (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B)
    (x : N.M) (y : (homDualModule T).M) (a : A.A) :
    evalTotal T N x (MulOpposite.op a • y) = MulOpposite.op a • evalTotal T N x y := by
  induction x using DirectSum.Decomposition.inductionOn N.grading with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, smul_add]
  | @homogeneous q x =>
    induction y using DirectSum.Decomposition.inductionOn (homDualModule T).grading with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
    | @homogeneous p f =>
      induction a using DirectSum.Decomposition.inductionOn A.grading with
      | zero => simp
      | add a b ha hb => simp only [MulOpposite.op_add, add_smul, map_add, ha, hb]
      | @homogeneous m a => exact evalTotal_op_smul_graded T N q p m x f a

/-- The pairing `(y, f) ↦ (t ↦ y · f t)` as a balanced bilinear map. -/
def evalBalanced (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B) :
    BalancedBilinearMap N (homDualBimodule T) (homPresentation T N).module where
  toLinearMap := evalTotal T N
  map_grading p q x y := evalTotal_mem T N p q x y
  map_d p x y := evalTotal_d T N p x y
  balance p q n x y b := evalTotal_balance_graded T N p q n x y b
  map_right x y a := evalTotal_op_smul T N x y a

/-- The homomorphism `c_N : N ⊗_B S ⟶ Hom^•_B(T, N)`, `y ⊗ f ↦ (t ↦ y · f t)`. -/
def evalHom (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B) :
    DifferentialGradedModule.Hom
      ((tensorDGFunctor (homDualBimodule T)).functor.obj N) (homPresentation T N).module :=
  ((tensorDGFunctor (homDualBimodule T)).universal N (homPresentation T N).module
    (evalBalanced T N)).choose

/-- `c_N` sends the pure tensor `y ⊗ f` to `t ↦ y · f t`. -/
theorem evalHom_pure (T : Bimodule A B) (N : DifferentialGradedModule.{u, u, u} B) (y : N.M)
    (f : (homDualModule T).M) :
    (evalHom T N).toFun
        (((tensorDGFunctor (homDualBimodule T)).pure N).toLinearMap y f) =
      evalTotal T N y f :=
  ((tensorDGFunctor (homDualBimodule T)).universal N (homPresentation T N).module
    (evalBalanced T N)).choose_spec.1 y f

/-- The internal hom functor acts on the comparison by postcomposition, on homogeneous
elements. -/
theorem homModuleFunctor_map_evalTotal_graded (T : Bimodule A B)
    {L M : DifferentialGradedModule.{u, u, u} B} (h : L ⟶ M) (q p : ℤ) (y : L.grading q)
    (f : (homDualModule T).grading p) :
    ((homModuleFunctor A B T.rightModule T.leftAction).map h).toFun
        (evalTotal T L (y : L.M) (f : (homDualModule T).M)) =
      evalTotal T M (h.toFun (y : L.M)) (f : (homDualModule T).M) := by
  have hmem : ((homModuleFunctor A B T.rightModule T.leftAction).map h).toFun
      (evalGraded T y f : (homPresentation T L).module.M) ∈
      (homPresentation T M).module.grading (q + p) :=
    ((homModuleFunctor A B T.rightModule T.leftAction).map h).map_grading (q + p) _
      (evalGraded T y f).property
  have hR : evalTotal T M (h.toFun (y : L.M)) (f : (homDualModule T).M) =
      (evalGraded T (h.gradedMap q y) f : (homPresentation T M).module.M) :=
    evalTotal_eq_evalGraded T M (h.gradedMap q y) f
  rw [evalTotal_eq_evalGraded T L y f, hR]
  refine (homPresentation T M).coe_eq_of_homogeneousEquiv (rfl : q + p = q + p)
    (⟨_, hmem⟩ : (homPresentation T M).module.grading (q + p)) _ ?_
  intro k t
  have hpost := homModuleFunctor_map_homogeneousEquiv_apply A B T.rightModule T.leftAction h
    (q + p) (evalGraded T y f) t
  refine hpost.trans ((congrArg h.toFun (homogeneousEquiv_evalGraded_apply T y f t)).trans ?_)
  refine Eq.trans ?_ (homogeneousEquiv_evalGraded_apply T (h.gradedMap q y) f t).symm
  exact h.map_smul (y : L.M) ((((homDualPresentation T).homogeneousEquiv p) f).1
    (t : T.rightModule.M))

/-- The internal hom functor acts on the comparison by postcomposition. -/
theorem homModuleFunctor_map_evalTotal (T : Bimodule A B)
    {L M : DifferentialGradedModule.{u, u, u} B} (h : L ⟶ M) (y : L.M)
    (f : (homDualModule T).M) :
    ((homModuleFunctor A B T.rightModule T.leftAction).map h).toFun (evalTotal T L y f) =
      evalTotal T M (h.toFun y) f := by
  have hzero : ((homModuleFunctor A B T.rightModule T.leftAction).map h).toFun
      (0 : (homPresentation T L).module.M) = 0 := map_zero _
  have hadd : ∀ u v : (homPresentation T L).module.M,
      ((homModuleFunctor A B T.rightModule T.leftAction).map h).toFun (u + v) =
        ((homModuleFunctor A B T.rightModule T.leftAction).map h).toFun u +
          ((homModuleFunctor A B T.rightModule T.leftAction).map h).toFun v :=
    fun u v ↦ map_add _ u v
  induction y using DirectSum.Decomposition.inductionOn L.grading with
  | zero =>
    simp only [map_zero, LinearMap.zero_apply]
    exact hzero
  | add y₁ y₂ hy₁ hy₂ =>
    simp only [map_add, LinearMap.add_apply]
    exact (hadd ..).trans (congrArg₂ _ hy₁ hy₂)
  | @homogeneous q y =>
    induction f using DirectSum.Decomposition.inductionOn (homDualModule T).grading with
    | zero =>
      simp only [map_zero]
      exact hzero
    | add f₁ f₂ hf₁ hf₂ =>
      simp only [map_add]
      exact (hadd ..).trans (congrArg₂ _ hf₁ hf₂)
    | @homogeneous p f => exact homModuleFunctor_map_evalTotal_graded T h q p y f

/-- The homomorphisms `c_N : N ⊗_B S ⟶ Hom^•_B(T, N)` as a natural transformation of functors on
differential graded modules. -/
def evalModuleNatTrans (T : Bimodule A B) :
    tensorCompFunctor (homDualBimodule T) ⟶
      homModuleFunctor A B T.rightModule T.leftAction where
  app N := evalHom T N
  naturality L M h := by
    refine tensorObj_hom_ext (homDualBimodule T) L _ _ fun y f ↦ ?_
    change (evalHom T M).toFun
        (((tensorCompFunctor (homDualBimodule T)).map h).toFun
          (((tensorDGFunctor (homDualBimodule T)).pure L).toLinearMap y f)) =
      ((homModuleFunctor A B T.rightModule T.leftAction).map h).toFun
        ((evalHom T L).toFun
          (((tensorDGFunctor (homDualBimodule T)).pure L).toLinearMap y f))
    refine Eq.trans ?_ (congrArg (fun z : (homPresentation T L).module.M ↦
      ((homModuleFunctor A B T.rightModule T.leftAction).map h).toFun z)
        (evalHom_pure T L y f)).symm
    refine Eq.trans ?_ (homModuleFunctor_map_evalTotal T h y f).symm
    rw [tensorCompFunctor_map_pure]
    exact evalHom_pure T M (h.toFun y) f

/-- The comparison on the homotopy categories, before descending along the quotient by
homotopy. -/
def evalHomotopyNatTransAux (T : Bimodule A B) :
    toHomotopyCategory B ⋙ tensorHomotopyFunctor (homDualBimodule T) ⟶
      toHomotopyCategory B ⋙ homHomotopyCategoryFunctor A B T.rightModule T.leftAction :=
  (tensorCompFunctorQuotientIso (homDualBimodule T)).inv ≫
    Functor.whiskerRight (evalModuleNatTrans T) (toHomotopyCategory A) ≫
      (homHomotopyDescent T.rightModule T.leftAction).inv

/-- The natural transformation `- ⊗_B S ⟶ Hom^•_B(T, -)` of functors `K(B, d) ⥤ K(A, d)`. -/
def evalHomotopyNatTrans (T : Bimodule A B) :
    tensorHomotopyFunctor (homDualBimodule T) ⟶
      homHomotopyCategoryFunctor A B T.rightModule T.leftAction :=
  CategoryTheory.Quotient.natTransLift (homotopyRel B) (evalHomotopyNatTransAux T)

/-- The component of the comparison on the homotopy categories at the class of a differential
graded module, through the two compatibilities with the quotient. -/
theorem evalHomotopyNatTrans_app (T : Bimodule A B)
    (N : DifferentialGradedModule.{u, u, u} B) :
    (evalHomotopyNatTrans T).app ((toHomotopyCategory B).obj N) =
      (tensorCompFunctorQuotientIso (homDualBimodule T)).inv.app N ≫
        (toHomotopyCategory A).map ((evalModuleNatTrans T).app N) ≫
          (homHomotopyDescent T.rightModule T.leftAction).inv.app N := by
  change (evalHomotopyNatTransAux T).app N = _
  rfl

/-- The natural transformation `- ⊗_B S ⟶ Hom^•_B(T, -)` of functors `K(B, d) ⥤ D(A, d)`. -/
def evalToDerivedCategoryNatTrans (T : Bimodule A B) :
    tensorFunctorToDerivedCategory (homDualBimodule T) ⟶
      homToDerivedCategory A B T.rightModule T.leftAction :=
  Functor.whiskerRight (evalHomotopyNatTrans T) (quasiIsomorphisms A).Q

end DifferentialGraded.Bimodule

end
