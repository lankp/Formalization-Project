/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorShift
public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimodulePropertyP
public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleTotalization
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorAlgebraComparison
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorBimoduleMap
public import Preliminaries.Tags.StacksAttribute

/-!
# The tensor product of two differential graded bimodules

Let `N` be a differential graded `(A, B)`-bimodule and `N'` a differential graded `(B, C)`-bimodule.
Then `N ⊗_B N'` is a differential graded `(A, C)`-bimodule.

## Main definitions

* `DifferentialGraded.Bimodule.compTensor`: the bimodule `N ⊗_B N'`.
* `DifferentialGraded.Bimodule.propertyPResolution`: a quasi-isomorphism `Ñ ⟶ N` from a bimodule
  with property (P).
* `DifferentialGraded.Bimodule.compTensorResolution`: the bimodule `Ñ ⊗_B Ñ'`.

## Main results

* `DifferentialGraded.Bimodule.isIso_derivedTensorBaseChangeComparison_iff`: the morphism
  `(A ⊗_R B) ⊗_B^𝐋 (B ⊗_R C) ⟶ A ⊗_R B ⊗_R C` is an isomorphism if and only if
  `(A ⊗_R B) ⊗_B^𝐋 (B ⊗_R C) ⟶ (A ⊗_R B) ⊗_B (B ⊗_R C)` is.

## References

* [Stacks Project, Tag 0BZ3](https://stacks.math.columbia.edu/tag/0BZ3)
* [Stacks Project, Tag 0BZ5](https://stacks.math.columbia.edu/tag/0BZ5)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex CochainComplex.HomComplex

namespace DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R]

/-- A homogeneous `C`-linear endomorphism of degree `n` of `T`, as a cochain of degree `n` of the
complex `T`. -/
def homogeneousMapCochain (C : DifferentialGradedAlgebra.{u, v} R)
    (T : DifferentialGradedModule.{u, v, w} C) (n : ℤ) (f : HomogeneousMap C T T n) :
    Cochain T.toCochainComplex T.toCochainComplex n :=
  Cochain.mk fun p q hpq ↦ ModuleCat.ofHom
    { toFun := fun x ↦ ⟨f.1 (x : T.M), by rw [← hpq]; exact f.2.1 p (x : T.M) x.2⟩
      map_add' := fun x y ↦ Subtype.ext (f.1.map_add (x : T.M) (y : T.M))
      map_smul' := fun r x ↦ Subtype.ext (f.1.map_smul r (x : T.M)) }

/-- The value of the cochain of `f` at a homogeneous element. -/
theorem homogeneousMapCochain_v (C : DifferentialGradedAlgebra.{u, v} R)
    (T : DifferentialGradedModule.{u, v, w} C) (n : ℤ) (f : HomogeneousMap C T T n)
    (p q : ℤ) (hpq : p + n = q) (x : T.grading p) :
    ((show T.grading q from ((homogeneousMapCochain C T n f).v p q hpq) x) : T.M) =
      f.1 (x : T.M) := rfl

/-- The linear map of the cochain of `f` is `f`. -/
theorem totalizeCochain_homogeneousMapCochain (C : DifferentialGradedAlgebra.{u, v} R)
    (T : DifferentialGradedModule.{u, v, w} C) (n : ℤ) (f : HomogeneousMap C T T n) :
    totalizeCochain C T n (homogeneousMapCochain C T n f) = f.1 := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn T.grading with
  | zero => simp [totalizeCochain]
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous p x =>
    rw [totalizeCochain_apply C T n p _ x]
    exact homogeneousMapCochain_v C T n f p (p + n) rfl x

/-- A cochain is determined by its linear map. -/
theorem totalizeCochain_injective (C : DifferentialGradedAlgebra.{u, v} R)
    (T : DifferentialGradedModule.{u, v, w} C) (n : ℤ)
    {f g : Cochain T.toCochainComplex T.toCochainComplex n}
    (h : totalizeCochain C T n f = totalizeCochain C T n g) : f = g := by
  refine Cochain.ext f g fun p q hpq ↦ ?_
  subst hpq
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  let x' : T.grading p := x
  have hx := congrArg (fun φ : T.M →ₗ[R] T.M ↦ φ (x' : T.M)) h
  rw [totalizeCochain_apply C T n p f x', totalizeCochain_apply C T n p g x'] at hx
  exact Subtype.ext hx

/-- The cochain of `f + g`. -/
theorem homogeneousMapCochain_add (C : DifferentialGradedAlgebra.{u, v} R)
    (T : DifferentialGradedModule.{u, v, w} C) (n : ℤ) (f g : HomogeneousMap C T T n) :
    homogeneousMapCochain C T n (f + g) =
      homogeneousMapCochain C T n f + homogeneousMapCochain C T n g := by
  refine totalizeCochain_injective C T n ?_
  rfl

/-- The cochain of `r • f`. -/
theorem homogeneousMapCochain_smul (C : DifferentialGradedAlgebra.{u, v} R)
    (T : DifferentialGradedModule.{u, v, w} C) (n : ℤ) (r : R) (f : HomogeneousMap C T T n) :
    homogeneousMapCochain C T n (r • f) = r • homogeneousMapCochain C T n f := by
  refine totalizeCochain_injective C T n ?_
  rfl

/-- The cochain of the identity. -/
theorem homogeneousMapCochain_id (C : DifferentialGradedAlgebra.{u, v} R)
    (T : DifferentialGradedModule.{u, v, w} C) :
    homogeneousMapCochain C T 0 ((dgCategory C).id T) =
      Cochain.ofHom (𝟙 T.toCochainComplex) := by
  refine totalizeCochain_injective C T 0 ?_
  rw [totalizeCochain_homogeneousMapCochain, totalizeCochain_id, dgCategory_id_val]

/-- The cochain of a composition. -/
theorem homogeneousMapCochain_comp (C : DifferentialGradedAlgebra.{u, v} R)
    (T : DifferentialGradedModule.{u, v, w} C) {m n k : ℤ} (h : m + n = k)
    (g : HomogeneousMap C T T m) (f : HomogeneousMap C T T n) :
    homogeneousMapCochain C T k ((dgCategory C).comp h g f) =
      (homogeneousMapCochain C T n f).comp (homogeneousMapCochain C T m g) (by lia) := by
  refine totalizeCochain_injective C T k ?_
  rw [totalizeCochain_homogeneousMapCochain, totalizeCochain_comp C T n m k (by lia),
    totalizeCochain_homogeneousMapCochain, totalizeCochain_homogeneousMapCochain,
    dgCategory_comp_val]

/-- The cochain of the differential of `f`. -/
theorem homogeneousMapCochain_differential (C : DifferentialGradedAlgebra.{u, v} R)
    (T : DifferentialGradedModule.{u, v, w} C) (n : ℤ) (f : HomogeneousMap C T T n) :
    homogeneousMapCochain C T (n + 1) ((dgCategory C).d f) =
      δ n (n + 1) (homogeneousMapCochain C T n f) := by
  refine totalizeCochain_injective C T (n + 1) ?_
  rw [totalizeCochain_homogeneousMapCochain, dgCategory_d_val]
  ext x
  rw [totalizeCochain_delta_apply C T n (homogeneousMapCochain C T n f) x,
    totalizeCochain_homogeneousMapCochain]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [← Int.cast_smul_eq_zsmul R, DifferentialGraded.intCast_negOnePow,
    DifferentialGraded.gradedSign_succ, neg_smul, ← sub_eq_add_neg]

end DifferentialGradedModule

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule

universe u

variable {R : Type u} [CommRing R] {A B C : DifferentialGradedAlgebra.{u, u} R}

/-- The multiplication by `a ∈ Aⁿ` on `N`, as a homogeneous `B`-linear endomorphism of degree `n`.
-/
def leftMulHomogeneous (N : Bimodule A B) {n : ℤ} (a : A.grading n) :
    HomogeneousMap B N.rightModule N.rightModule n :=
  ⟨leftActionTotal A B N.rightModule N.leftAction.1 (a : A.A), by
    rw [mem_homogeneousMapSubmodule]
    refine ⟨fun i x hx ↦ leftActionTotal_apply_mem A B N.rightModule N.leftAction.1 a
      (⟨x, hx⟩ : N.rightModule.grading i), fun b x ↦ ?_⟩
    induction b using DirectSum.Decomposition.inductionOn B.grading with
    | zero => simp
    | @homogeneous q b =>
      exact leftActionTotal_commutes A B N.rightModule N.leftAction.1 N.leftAction.2 a b x
    | add b c hb hc => simp only [MulOpposite.op_add, add_smul, map_add, hb, hc]⟩

/-- The linear map of `leftMulHomogeneous N a`. -/
@[simp] theorem leftMulHomogeneous_val (N : Bimodule A B) {n : ℤ} (a : A.grading n) :
    (leftMulHomogeneous N a).1 = leftActionTotal A B N.rightModule N.leftAction.1 (a : A.A) :=
  rfl

/-- Left multiplication by a sum is the sum of the left multiplications. -/
theorem leftMulHomogeneous_add (N : Bimodule A B) {n : ℤ} (a b : A.grading n) :
    leftMulHomogeneous N (a + b) = leftMulHomogeneous N a + leftMulHomogeneous N b :=
  Subtype.ext (map_add (leftActionTotal A B N.rightModule N.leftAction.1) (a : A.A) b)

/-- Left multiplication by a scalar multiple is the scalar multiple of the left multiplication. -/
theorem leftMulHomogeneous_smul (N : Bimodule A B) {n : ℤ} (r : R) (a : A.grading n) :
    leftMulHomogeneous N (r • a) = r • leftMulHomogeneous N a :=
  Subtype.ext (map_smul (leftActionTotal A B N.rightModule N.leftAction.1) r (a : A.A))

/-- The unit of `A` acts as the identity. -/
theorem leftMulHomogeneous_one (N : Bimodule A B) :
    leftMulHomogeneous N (⟨1, SetLike.one_mem_graded A.grading⟩ : A.grading 0) =
      (dgCategory B).id N.rightModule :=
  Subtype.ext (leftActionTotal_one A B N.rightModule N.leftAction.1)

/-- A product of homogeneous elements acts as the composite of their actions. -/
theorem leftMulHomogeneous_mul (N : Bimodule A B) {n m : ℤ} (a : A.grading n) (b : A.grading m) :
    leftMulHomogeneous N
        (⟨(a : A.A) * (b : A.A), SetLike.mul_mem_graded a.property b.property⟩ :
          A.grading (n + m)) =
      (dgCategory B).comp (rfl : n + m = n + m) (leftMulHomogeneous N a)
        (leftMulHomogeneous N b) :=
  Subtype.ext (by
    rw [dgCategory_comp_val, leftMulHomogeneous_val, leftMulHomogeneous_val,
      leftMulHomogeneous_val, leftActionTotal_mul A B N.rightModule N.leftAction.1 a b,
      leftActionTotal_apply A B N.rightModule N.leftAction.1 n a,
      leftActionTotal_apply A B N.rightModule N.leftAction.1 m b, Module.End.mul_eq_comp])

/-- The differential of `A` acts by the differential of the differential graded category. -/
theorem leftMulHomogeneous_d (N : Bimodule A B) {n : ℤ} (a : A.grading n) :
    leftMulHomogeneous N (⟨A.d a, A.d_mem n a a.property⟩ : A.grading (n + 1)) =
      (dgCategory B).d (leftMulHomogeneous N a) :=
  Subtype.ext (by
    rw [dgCategory_d_val]
    ext x
    have h := leftActionTotal_leibniz A B N.rightModule N.leftAction.1 a x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      leftMulHomogeneous_val]
    rw [← Int.cast_smul_eq_zsmul R, DifferentialGraded.intCast_negOnePow] at h
    change leftActionTotal A B N.rightModule N.leftAction.1 (A.d (a : A.A)) x = _
    rw [h]
    abel)

/-- The multiplication by `a ∈ Aⁿ` on `N ⊗_B N'`, as a cochain of degree `n`. -/
def compAction (N : Bimodule A B) (N' : Bimodule B C) (n : ℤ) :
    A.grading n →ₗ[R] Cochain (tensorObj N' N.rightModule).toCochainComplex
      (tensorObj N' N.rightModule).toCochainComplex n where
  toFun a := homogeneousMapCochain C (tensorObj N' N.rightModule) n
    ((tensorDGFunctor N').functor.map (leftMulHomogeneous N a))
  map_add' a b := by
    rw [leftMulHomogeneous_add, (tensorDGFunctor N').functor.map_add,
      homogeneousMapCochain_add]
  map_smul' r a := by
    rw [RingHom.id_apply, leftMulHomogeneous_smul, (tensorDGFunctor N').functor.map_smul,
      homogeneousMapCochain_smul]

/-- The value of `compAction`. -/
theorem compAction_apply (N : Bimodule A B) (N' : Bimodule B C) (n : ℤ) (a : A.grading n) :
    compAction N N' n a = homogeneousMapCochain C (tensorObj N' N.rightModule) n
      ((tensorDGFunctor N').functor.map (leftMulHomogeneous N a)) := rfl

/-- The action of `A` on the complex `N ⊗_B N'`. -/
def compLeftAction (N : Bimodule A B) (N' : Bimodule B C) :
    A.LeftAction (tensorObj N' N.rightModule).toCochainComplex where
  action := compAction N N'
  map_one := by
    rw [compAction_apply, leftMulHomogeneous_one, (tensorDGFunctor N').functor.map_id,
      homogeneousMapCochain_id]
  map_mul n m a b := by
    rw [compAction_apply, compAction_apply, compAction_apply, leftMulHomogeneous_mul,
      (tensorDGFunctor N').functor.map_comp, homogeneousMapCochain_comp]
  map_d n a := by
    rw [compAction_apply, compAction_apply, leftMulHomogeneous_d,
      (tensorDGFunctor N').functor.map_d, homogeneousMapCochain_differential]

/-- The differential graded `(A, C)`-bimodule `N ⊗_B N'`. -/
@[stacks 0BZ3 "the composite bimodule N'' = N (x)_B N' as an (A, C)-bimodule"]
def compTensor (N : Bimodule A B) (N' : Bimodule B C) : Bimodule A C where
  rightModule := tensorObj N' N.rightModule
  leftAction :=
    ⟨compLeftAction N N', fun n a ↦
      ⟨(tensorDGFunctor N').functor.map (leftMulHomogeneous N a), fun p x ↦
        homogeneousMapCochain_v C (tensorObj N' N.rightModule) n _ p (p + n) rfl x⟩⟩

/-- In `N ⊗_B N'`, `a (x ⊗ y) = (a x) ⊗ y`. -/
theorem compTensor_leftActionTotal_tensorPure (N : Bimodule A B) (N' : Bimodule B C) {n : ℤ}
    (a : A.grading n) (x : N.rightModule.M) (y : N'.rightModule.M) :
    leftActionTotal A C (compTensor N N').rightModule (compTensor N N').leftAction.1 (a : A.A)
        ((tensorPure N' N.rightModule).toLinearMap x y) =
      (tensorPure N' N.rightModule).toLinearMap
        (leftActionTotal A B N.rightModule N.leftAction.1 (a : A.A) x) y := by
  rw [leftActionTotal_apply A C (compTensor N N').rightModule (compTensor N N').leftAction.1 n a]
  change totalizeCochain C (tensorObj N' N.rightModule) n
    (compAction N N' n a) _ = _
  rw [compAction_apply, totalizeCochain_homogeneousMapCochain]
  exact (tensorDGFunctor N').map_pure (leftMulHomogeneous N a) x y

/-- A differential graded bimodule `Ñ` with property (P) and a quasi-isomorphism to `N`. -/
def propertyPResolution (N : Bimodule A B) : Bimodule A B :=
  (DifferentialGraded.Bimodule.exists_propertyP_resolution A B N).choose

/-- The quasi-isomorphism `Ñ ⟶ N`. -/
def propertyPResolutionHom (N : Bimodule A B) : propertyPResolution N ⟶ N :=
  (DifferentialGraded.Bimodule.exists_propertyP_resolution A B N).choose_spec.choose

/-- The morphism `Ñ ⟶ N` is a quasi-isomorphism. -/
theorem quasiIso_propertyPResolutionHom (N : Bimodule A B) :
    QuasiIso ((forgetToCochainComplex B).map (propertyPResolutionHom N).rightHom) :=
  (DifferentialGraded.Bimodule.exists_propertyP_resolution A B N).choose_spec.choose_spec.1

/-- The bimodule `Ñ` has property (P). -/
theorem nonempty_propertyPFiltration_propertyPResolution (N : Bimodule A B) :
    Nonempty (PropertyPFiltration (toTensorModule A B (propertyPResolution N))) :=
  (DifferentialGraded.Bimodule.exists_propertyP_resolution A B N).choose_spec.choose_spec.2

/-- The differential graded `(A, C)`-bimodule `Ñ ⊗_B Ñ'`. -/
@[stacks 0BZ5 "the bimodule N'' described in the proof"]
def compTensorResolution (N : Bimodule A B) (N' : Bimodule B C) : Bimodule A C :=
  compTensor (propertyPResolution N) (propertyPResolution N')

/-- The isomorphism `(A ⊗_R B) ⊗_B (B ⊗_R C) ≅ A ⊗_R B ⊗_R C` in `D(C, d)`. -/
def baseChangeComparisonIso (A B C : DifferentialGradedAlgebra.{u, u} R) :
    (tensorFunctorToDerivedCategory (baseChangeBimodule B C)).obj
        ((toHomotopyCategory B).obj (baseChangeModule A B)) ≅
      (quasiIsomorphisms C).Q.obj
        ((toHomotopyCategory C).obj (baseChangeModule (A.tensorProduct B) C)) :=
  (quasiIsomorphisms C).Q.mapIso
      ((tensorCompFunctorQuotientIso (baseChangeBimodule B C)).app (baseChangeModule A B)).symm ≪≫
    (quasiIsomorphisms C).Q.mapIso ((toHomotopyCategory C).mapIso (tripleTensorIso A B C))

/-- The morphism `(A ⊗_R B) ⊗_B^𝐋 (B ⊗_R C) ⟶ A ⊗_R B ⊗_R C` is the composition through
`(A ⊗_R B) ⊗_B (B ⊗_R C)`. -/
theorem derivedTensorBaseChangeComparison_eq (A B C : DifferentialGradedAlgebra.{u, u} R) :
    derivedTensorBaseChangeComparison A B C =
      (derivedTensorFunctorCounit (baseChangeBimodule B C)).app
          ((toHomotopyCategory B).obj (baseChangeModule A B)) ≫
        (baseChangeComparisonIso A B C).hom := rfl

/-- The morphism `(A ⊗_R B) ⊗_B^𝐋 (B ⊗_R C) ⟶ A ⊗_R B ⊗_R C` is an isomorphism if and only if
`(A ⊗_R B) ⊗_B^𝐋 (B ⊗_R C) ⟶ (A ⊗_R B) ⊗_B (B ⊗_R C)` is. -/
theorem isIso_derivedTensorBaseChangeComparison_iff (A B C : DifferentialGradedAlgebra.{u, u} R) :
    IsIso (derivedTensorBaseChangeComparison A B C) ↔
      IsIso ((derivedTensorFunctorCounit (baseChangeBimodule B C)).app
        ((toHomotopyCategory B).obj (baseChangeModule A B))) := by
  rw [derivedTensorBaseChangeComparison_eq]
  exact ⟨fun _ ↦ IsIso.of_isIso_comp_right _ (baseChangeComparisonIso A B C).hom,
    fun _ ↦ inferInstance⟩

end DifferentialGraded.Bimodule

end
