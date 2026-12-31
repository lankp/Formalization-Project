/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Endomorphism/BimoduleToTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleOfTensor

/-!
# Bimodules as modules over the graded tensor product

A differential graded `(A, B)`-bimodule is a right differential graded module over the graded tensor
product `Aᵒᵖ ⊗ B`, with `x · (a ⊗ b) = (-1)^{|a||x|} a x b`.

## Main definitions

* `DifferentialGraded.Bimodule.toLeftModule`: the left differential graded `A`-module of a bimodule
* `DifferentialGraded.Bimodule.oppositeActionAlgHom`: the left action of `A` as a right action of
  `Aᵒᵖ`
* `DifferentialGraded.Bimodule.tensorActionAlgHom`: the action of `Aᵒᵖ ⊗ B` as a homomorphism of
  algebras
* `DifferentialGraded.Bimodule.toTensorModule`: the right differential graded module over `Aᵒᵖ ⊗ B`

## Main results

* `DifferentialGraded.Bimodule.factorActions_antiCommute`: the two actions commute up to the sign
* `DifferentialGraded.Bimodule.tensorAction_tmul_formula`: the action of `a ⊗ b`

## References

* [Stacks Project, Tag 0FQJ](https://stacks.math.columbia.edu/tag/0FQJ)
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R]

namespace DifferentialGraded.Bimodule

variable (A : DifferentialGradedAlgebra R) (B : DifferentialGradedAlgebra R)

/-- The left differential graded `A`-module underlying a differential graded bimodule. -/
noncomputable abbrev toLeftModule (M : Bimodule A B) : LeftModule A := by
  let L := M.leftAction.1
  let φ := leftActionAlgHom A B M.rightModule L
  letI : Module A.A M.rightModule.M := Module.compHom M.rightModule.M φ.toRingHom
  haveI : IsScalarTower R A.A M.rightModule.M := ⟨fun r a x ↦ by
    change (φ (r • a)) x = r • ((φ a) x)
    simp [φ, map_smul]⟩
  refine {
    M := M.rightModule.M
    grading := M.rightModule.grading
    d := M.rightModule.d
    d_comp_d := M.rightModule.d_comp_d
    smul_mem := ?_
    d_mem := M.rightModule.d_mem
    leibniz := ?_ }
  · intro n p a x ha hx
    change (φ a) x ∈ M.rightModule.grading (n + p)
    change leftActionTotal A B M.rightModule L a x ∈ _
    simpa only [add_comm] using
      leftActionTotal_apply_mem A B M.rightModule L ⟨a, ha⟩ ⟨x, hx⟩
  · intro n p a x ha hx
    exact leftActionTotal_leibniz A B M.rightModule L ⟨a, ha⟩ x

/-- The left action of `A` on a differential graded bimodule, as a right action of the graded
opposite of `A`. -/
noncomputable def oppositeActionAlgHom (M : Bimodule A B) :
    (oppAlgebra A).A →ₐ[R] MulOpposite (Module.End R M.rightModule.M) :=
  transportRightActionAlgHom ((leftRightEquivalence R A).underlying (toLeftModule A B M))
    (DifferentialGradedModule.rightActionAlgHom (oppAlgebra A)
      ((leftRightEquivalence R A).equivalence.functor.obj (toLeftModule A B M)))

/-- On homogeneous elements the right action of the graded opposite of `A` is the left action of `A`
up to the Koszul sign. -/
theorem unop_oppositeActionAlgHom_apply (M : Bimodule A B) {m p : ℤ} {a : (oppAlgebra A).A}
    (ha : a ∈ (oppAlgebra A).grading m) {x : M.rightModule.M} (hx : x ∈ M.rightModule.grading p) :
    MulOpposite.unop (oppositeActionAlgHom A B M a) x =
      (m * p).negOnePow • leftActionTotal A B M.rightModule M.leftAction.1
        ((DifferentialGradedAlgebra.opposite R A).equiv a) x := by
  let E := leftRightEquivalence R A
  let L := toLeftModule A B M
  have h := E.action L m p a ((E.underlying L).symm x) ha
    ((E.grading L p _).mpr ((congrArg (· ∈ L.grading p)
      ((E.underlying L).apply_symm_apply x)).mpr hx))
  rw [LinearEquiv.apply_symm_apply] at h
  exact (transportRightActionAlgHom_apply _ _ a x).trans h

/-- The left and right actions on a differential graded bimodule anticommute by the Koszul sign,
once the left action is written as a right action of the graded opposite. -/
theorem factorActions_antiCommute (M : Bimodule A B) {m n : ℤ}
    (a : (oppAlgebra A).grading m) (b : B.grading n) :
    oppositeActionAlgHom A B M a * DifferentialGradedModule.rightActionAlgHom B M.rightModule b =
      (-1 : ℤˣ) ^ (n * m) • (DifferentialGradedModule.rightActionAlgHom B M.rightModule b *
        oppositeActionAlgHom A B M a) := by
  refine MulOpposite.unop_injective (LinearMap.ext fun x ↦ ?_)
  induction x using DirectSum.Decomposition.inductionOn M.rightModule.grading with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous p x =>
    have haA := ((DifferentialGradedAlgebra.opposite R A).mem_grading_iff m _).mp a.2
    have hsign : (m * p).negOnePow = (n * m).negOnePow * (m * (p + n)).negOnePow := by
      rw [← Int.negOnePow_add, show n * m + m * (p + n) = m * p + 2 * (m * n) by ring,
        Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
    rw [unop_units_smul_apply, MulOpposite.unop_mul, MulOpposite.unop_mul, Module.End.mul_apply,
      Module.End.mul_apply, DifferentialGradedModule.rightActionAlgHom_apply,
      DifferentialGradedModule.rightActionAlgHom_apply,
      unop_oppositeActionAlgHom_apply A B M a.2 x.2,
      unop_oppositeActionAlgHom_apply A B M a.2 (M.rightModule.smul_mem p n x b x.2 b.2),
      leftActionTotal_commutes A B M.rightModule M.leftAction.1 M.leftAction.2 ⟨_, haA⟩ b x,
      smul_comm, hsign, smul_smul]

/-- The two actions on a differential graded bimodule, combined into an algebra homomorphism from
the graded tensor product into the opposite endomorphism algebra. -/
noncomputable def tensorActionAlgHom (M : Bimodule A B) :
    (tensorAlgebra A B).A →ₐ[R] MulOpposite (Module.End R M.rightModule.M) :=
  liftTensorActionAlgHom M.rightModule.M (oppositeActionAlgHom A B M)
    (DifferentialGradedModule.rightActionAlgHom B M.rightModule)
    fun _ _ a b ↦ factorActions_antiCommute A B M a b

/-- The combined action of a pure tensor on a homogeneous element is the signed composite of the
left and right actions. -/
theorem tensorAction_tmul_formula (M : Bimodule A B) {m n p : ℤ}
    (a : (oppAlgebra A).grading m) (b : B.grading n) (x : M.rightModule.grading p) :
    letI := moduleOfAlgHom (tensorAlgebra A B) M.rightModule.M (tensorActionAlgHom A B M)
    (MulOpposite.op (GradedTensorProduct.tmul (R := R) (𝒜 := (oppAlgebra A).grading)
        (ℬ := B.grading) (a : (oppAlgebra A).A) (b : B.A) : (tensorAlgebra A B).A) :
        MulOpposite (tensorAlgebra A B).A) • (x : M.rightModule.M) =
      (m * p).negOnePow •
        leftActionTotal A B M.rightModule M.leftAction.1
          ((DifferentialGradedAlgebra.opposite R A).equiv a)
          (MulOpposite.op (b : B.A) • (x : M.rightModule.M)) := by
  have haA := ((DifferentialGradedAlgebra.opposite R A).mem_grading_iff m _).mp a.2
  refine (liftedTensorAction_smul_tmul M.rightModule.M (oppositeActionAlgHom A B M)
    (DifferentialGradedModule.rightActionAlgHom B M.rightModule)
    (fun _ _ a b ↦ factorActions_antiCommute A B M a b) a.1 b.1 x.1).trans ?_
  rw [unop_oppositeActionAlgHom_apply A B M a.2 x.2,
    DifferentialGradedModule.rightActionAlgHom_apply, smul_comm,
    ← leftActionTotal_commutes A B M.rightModule M.leftAction.1 M.leftAction.2 ⟨_, haA⟩ b x.1]

/-- The combined action on a fixed element, as a linear map. -/
private noncomputable def tensorActionLinear (M : Bimodule A B) (x : M.rightModule.M) :
    (tensorAlgebra A B).A →ₗ[R] M.rightModule.M :=
  LinearMap.applyₗ x ∘ₗ (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ
    (tensorActionAlgHom A B M).toLinearMap

/-- The combined action respects the grading. -/
theorem tensorAction_smul_mem (M : Bimodule A B) {p q : ℤ} (t : (tensorAlgebra A B).A)
    (ht : t ∈ (tensorAlgebra A B).grading q) (x : M.rightModule.M)
    (hx : x ∈ M.rightModule.grading p) :
    letI := moduleOfAlgHom (tensorAlgebra A B) M.rightModule.M (tensorActionAlgHom A B M)
    (MulOpposite.op t : MulOpposite (tensorAlgebra A B).A) • x ∈
      M.rightModule.grading (p + q) := by
  suffices h : DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra A) B q ≤
      (M.rightModule.grading (p + q)).comap (tensorActionLinear A B M x) from h ht
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, j, a, b, ha, hb, hij, rfl⟩
  have haA := ((DifferentialGradedAlgebra.opposite R A).mem_grading_iff i a).mp ha
  have h := leftActionTotal_apply_mem A B M.rightModule M.leftAction.1 ⟨_, haA⟩
    ⟨_, M.rightModule.smul_mem p j x b hx hb⟩
  rw [show p + j + i = p + q by lia] at h
  exact (congrArg (· ∈ M.rightModule.grading (p + q))
    (tensorAction_tmul_formula A B M ⟨a, ha⟩ ⟨b, hb⟩ ⟨x, hx⟩)).mpr (zsmul_mem h _)

/-- The Leibniz rule for the combined action of a pure tensor. -/
private theorem tensorActionLinear_tmul_leibniz (M : Bimodule A B) {m n p : ℤ}
    (a : (oppAlgebra A).grading m) (b : B.grading n) (x : M.rightModule.grading p) :
    M.rightModule.d (tensorActionLinear A B M x (GradedTensorProduct.tmul (R := R)
        (𝒜 := (oppAlgebra A).grading) (ℬ := B.grading) a.1 b.1)) =
      tensorActionLinear A B M (M.rightModule.d x) (GradedTensorProduct.tmul (R := R)
          (𝒜 := (oppAlgebra A).grading) (ℬ := B.grading) a.1 b.1) +
        (p.negOnePow : ℤ) • tensorActionLinear A B M x ((tensorAlgebra A B).d
          (GradedTensorProduct.tmul (R := R) (𝒜 := (oppAlgebra A).grading) (ℬ := B.grading)
            a.1 b.1)) := by
  have haA := ((DifferentialGradedAlgebra.opposite R A).mem_grading_iff m _).mp a.2
  have h {i j k : ℤ} (a : (oppAlgebra A).grading i) (b : B.grading j)
      (x : M.rightModule.grading k) : tensorActionLinear A B M x (GradedTensorProduct.tmul (R := R)
        (𝒜 := (oppAlgebra A).grading) (ℬ := B.grading) a.1 b.1) = _ :=
    tensorAction_tmul_formula A B M a b x
  have h₁ : (m * p).negOnePow = p.negOnePow * ((m + 1) * p).negOnePow := by
    rw [← Int.negOnePow_add, show p + (m + 1) * p = m * p + 2 * p by ring, Int.negOnePow_add,
      Int.negOnePow_two_mul, mul_one]
  have h₂ : (m * p).negOnePow * m.negOnePow = (m * (p + 1)).negOnePow := by
    rw [← Int.negOnePow_add, mul_add_one]
  rw [DifferentialGradedAlgebra.tensorProductDifferential_tmul (oppAlgebra A) B m a b, map_add,
    map_zsmul, h a b x, h a b ⟨_, M.rightModule.d_mem p x x.2⟩,
    h ⟨_, (oppAlgebra A).d_mem m a a.2⟩ b x, h a ⟨_, B.d_mem n b b.2⟩ x,
    LinearMap.map_smul_of_tower, leftActionTotal_leibniz A B M.rightModule M.leftAction.1 ⟨_, haA⟩,
    M.rightModule.leibniz p n x b x.2 b.2, map_add, map_zsmul,
    (DifferentialGradedAlgebra.opposite R A).map_d]
  simp only [← Units.smul_def, smul_add, smul_smul]
  rw [h₂, ← h₁, show p.negOnePow * (m.negOnePow * (m * p).negOnePow) =
    (m * p).negOnePow * (m.negOnePow * p.negOnePow) by ac_rfl]
  abel

/-- The Leibniz rule for the combined action. -/
theorem tensorAction_leibniz (M : Bimodule A B) {p q : ℤ} (t : (tensorAlgebra A B).A)
    (ht : t ∈ (tensorAlgebra A B).grading q) (x : M.rightModule.M)
    (hx : x ∈ M.rightModule.grading p) :
    letI := moduleOfAlgHom (tensorAlgebra A B) M.rightModule.M (tensorActionAlgHom A B M)
    M.rightModule.d ((MulOpposite.op t : MulOpposite (tensorAlgebra A B).A) • x) =
      (MulOpposite.op t : MulOpposite (tensorAlgebra A B).A) • M.rightModule.d x +
        (p.negOnePow : ℤ) •
          ((MulOpposite.op ((tensorAlgebra A B).d t) :
            MulOpposite (tensorAlgebra A B).A) • x) := by
  let f := tensorActionLinear A B M x
  refine LinearMap.eqOn_span (f := M.rightModule.d ∘ₗ f)
    (g := tensorActionLinear A B M (M.rightModule.d x) +
      (p.negOnePow : ℤ) • (f ∘ₗ (tensorAlgebra A B).d)) ?_ ht
  rintro _ ⟨i, j, a, b, ha, hb, hij, rfl⟩
  exact tensorActionLinear_tmul_leibniz A B M ⟨a, ha⟩ ⟨b, hb⟩ ⟨x, hx⟩

/-- A differential graded `(A, B)`-bimodule, regarded as a right differential graded module over
the graded tensor product of the graded opposite of `A` with `B`. -/
noncomputable abbrev toTensorModule (M : Bimodule A B) :
    DifferentialGradedModule (tensorAlgebra A B) := by
  let T := tensorAlgebra A B
  let F := tensorActionAlgHom A B M
  letI : Module (MulOpposite T.A) M.rightModule.M := moduleOfAlgHom T M.rightModule.M F
  letI : IsScalarTower R (MulOpposite T.A) M.rightModule.M :=
    moduleOfAlgHom_isScalarTower T M.rightModule.M F
  refine {
    M := M.rightModule.M
    grading := M.rightModule.grading
    d := M.rightModule.d
    d_comp_d := M.rightModule.d_comp_d
    smul_mem := ?_
    d_mem := M.rightModule.d_mem
    leibniz := ?_ }
  · intro n m x t hx ht
    exact tensorAction_smul_mem A B M t ht x hx
  · intro n m x t hx ht
    exact tensorAction_leibniz A B M t ht x hx

end DifferentialGraded.Bimodule
