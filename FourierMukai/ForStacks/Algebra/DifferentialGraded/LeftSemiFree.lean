/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import StacksFrontier.Algebra.DifferentialGraded.Module.BalancedTensor
public import StacksFrontier.Algebra.DifferentialGraded.Module.BaseChangeTensorKFlat

/-!
# Semi-free left differential graded modules and their tensor products

Let `A` be a differential graded algebra over a commutative ring `R`.  A left differential graded
`A`-module `F` is semi-free if it is bounded above and its underlying graded `A`-module has a basis
$\{e_\lambda\}$ of homogeneous elements.  For a right differential graded `A`-module `V` the tensor
product $V\otimes_AF$ then has the elements $\sum_\lambda v_\lambda\otimes e_\lambda$ with unique
$v_\lambda\in V$.  This file develops these coordinates and the differential in them.

## Main definitions

* `DifferentialGraded.LeftModule.IsSemiFree`: semi-free left modules.
* `DifferentialGraded.LeftModule.tensorCoords`: the coordinates of $v\otimes f$.
* `DifferentialGraded.LeftModule.coordsD`: the differential of $V\otimes_AF$ in coordinates.

## Main results

* `DifferentialGraded.LeftModule.repr_mem_grading`: the coordinates of a homogeneous element.
* `DifferentialGraded.LeftModule.coordsD_tensorCoords`: the differential of $v\otimes f$.
* `DifferentialGraded.LeftModule.coordsD_coordsD`: the differential has square zero.

## Implementation notes

The gradings of AxiomMath are cohomological: the homological degree `m` of [Avr98] is the degree
`-m`, and "bounded below" reads "bounded above".

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, §1.3.

## Tags

differential graded module, semi-free, tensor product
-/

@[expose] public section

universe u

open DirectSum

namespace DifferentialGraded.LeftModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R}

/-- **Semi-free left differential graded modules** ([Avr98, §1.3]): the module is bounded above and
its underlying graded `A`-module has a basis of homogeneous elements.

Source statement: "A bounded below DG module $F$ over $A$ is semi-free if its underlying
$A^\natural$-module $F^\natural$ has a basis $\{e_\lambda\}_{\lambda\in\Lambda}$."

The homological degree `m` of the source is the degree `-m`, so that "bounded below" is "bounded
above". -/
class IsSemiFree (F : LeftModule A) : Prop where
  /-- The components of large degree vanish. -/
  exists_forall_grading_eq_bot : ∃ N : ℤ, ∀ k : ℤ, N < k → F.grading k = ⊥
  /-- The underlying graded module has a basis of homogeneous elements. -/
  exists_basis : ∃ (Λ : Type u) (deg : Λ → ℤ) (b : Module.Basis Λ A.A F.M),
    ∀ l, b l ∈ F.grading (deg l)

variable {F : LeftModule A} {Λ : Type u} {deg : Λ → ℤ} (b : Module.Basis Λ A.A F.M)

/-- The coordinates of a homogeneous element of degree `q` in a basis of homogeneous elements
$e_\lambda$ are homogeneous of degree $q-|e_\lambda|$. -/
theorem repr_mem_grading (hb : ∀ l, b l ∈ F.grading (deg l)) {q : ℤ} {f : F.M}
    (hf : f ∈ F.grading q) (l : Λ) : b.repr f l ∈ A.grading (q - deg l) := by
  classical
  let c : Λ →₀ A.A := (b.repr f).sum fun m a ↦
    Finsupp.single m (decompose A.grading a (q - deg m) : A.A)
  have hdec (m : Λ) (a : A.A) : (decompose F.grading (a • b m) q : F.M) =
      (decompose A.grading a (q - deg m) : A.A) • b m := by
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | add a a' ha ha' =>
      simp only [add_smul, decompose_add, DirectSum.add_apply, Submodule.coe_add, ha, ha']
    | @homogeneous k a =>
      have hmem := F.smul_mem k (deg m) a (b m) a.2 (hb m)
      by_cases h : k + deg m = q
      · obtain rfl : k = q - deg m := by lia
        rw [h] at hmem
        rw [decompose_of_mem_same _ hmem, decompose_of_mem_same _ a.2]
      · rw [decompose_of_mem_ne _ hmem h, decompose_of_mem_ne _ a.2 (by lia), zero_smul]
  have hc : b.repr.symm c = f := by
    rw [← decompose_of_mem_same F.grading hf]
    conv_rhs => rw [← b.linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum,
      decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    simp only [c, Finsupp.sum, map_sum, b.repr_symm_single, hdec]
  have hl : b.repr f l = c l := by rw [← hc, LinearEquiv.apply_symm_apply]
  rw [hl, Finsupp.sum_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rw [Finsupp.single_apply]
  split_ifs with h
  · exact h ▸ SetLike.coe_mem _
  · exact zero_mem _

/-- If `A` vanishes in positive degrees, the boundary $de_\lambda$ of a basis element is a
combination of basis elements of larger degree (of smaller homological degree). -/
theorem lt_of_repr_d_ne_zero (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥)
    (hb : ∀ l, b l ∈ F.grading (deg l)) {l m : Λ} (h : b.repr (F.d (b l)) m ≠ 0) :
    deg l < deg m := by
  by_contra hlm
  have hmem := repr_mem_grading b hb (F.d_mem _ _ (hb l)) m
  rw [hA _ (by lia), Submodule.mem_bot] at hmem
  exact h hmem

variable (V : DifferentialGradedModule.{u, u, u} A)

/-- The coordinates $(v\,a_\lambda)_\lambda$ of $v\otimes f\in V\otimes_AF$, for
$f=\sum_\lambda a_\lambda e_\lambda$. -/
noncomputable def tensorCoords : V.M →ₗ[R] F.M →ₗ[R] (Λ →₀ V.M) :=
  LinearMap.mk₂ R (fun v f ↦ (b.repr f).mapRange (fun a ↦ MulOpposite.op a • v) (zero_smul _ v))
    (fun _ _ _ ↦ Finsupp.ext fun _ ↦ smul_add _ _ _)
    (fun _ _ _ ↦ Finsupp.ext fun _ ↦ smul_comm _ _ _)
    (fun v f f' ↦ Finsupp.ext fun l ↦ by
      rw [Finsupp.mapRange_apply, map_add, Finsupp.add_apply, MulOpposite.op_add, add_smul,
        Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply])
    fun r v f ↦ Finsupp.ext fun l ↦ by
      have h : b.repr (r • f) = r • b.repr f := (b.repr.restrictScalars R).map_smul r f
      rw [Finsupp.mapRange_apply, h, Finsupp.smul_apply, MulOpposite.op_smul, smul_assoc,
        Finsupp.smul_apply, Finsupp.mapRange_apply]

/-- The coordinate of $v\otimes f$ at the basis element $e_\lambda$ is $v\,a_\lambda$, where
$a_\lambda$ is the coefficient of $f$ at $e_\lambda$. -/
@[simp]
theorem tensorCoords_apply (v : V.M) (f : F.M) (l : Λ) :
    tensorCoords b V v f l = MulOpposite.op (b.repr f l) • v :=
  rfl

/-- The coordinates of $v\otimes e_\lambda$. -/
@[simp]
theorem tensorCoords_basis (v : V.M) (l : Λ) :
    tensorCoords b V v (b l) = Finsupp.single l v := by
  classical
  ext m
  rw [tensorCoords_apply, b.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- The coordinates of $v\otimes af$ are those of $va\otimes f$. -/
theorem tensorCoords_smul (v : V.M) (a : A.A) (f : F.M) :
    tensorCoords b V v (a • f) = tensorCoords b V (MulOpposite.op a • v) f := by
  ext m
  simp [mul_smul]

/-- The differential of $V\otimes_AF$ in coordinates: the coordinates of $v\otimes e_\lambda$ are
mapped to those of $dv\otimes e_\lambda+(-1)^{|v|}v\otimes de_\lambda$. -/
noncomputable def coordsD : (Λ →₀ V.M) →ₗ[R] (Λ →₀ V.M) :=
  Finsupp.lsum R fun l ↦ Finsupp.lsingle l ∘ₗ V.d +
    (tensorCoords b V).flip (F.d (b l)) ∘ₗ DifferentialGradedModule.absKoszulSign V

/-- For `v` homogeneous of degree `p`, the differential of $v\otimes e_\lambda$ is
$dv\otimes e_\lambda+(-1)^pv\otimes de_\lambda$, in coordinates. -/
theorem coordsD_single (l : Λ) {p : ℤ} {v : V.M} (hv : v ∈ V.grading p) :
    coordsD b V (Finsupp.single l v) = Finsupp.single l (V.d v) +
      (p.negOnePow : ℤ) • tensorCoords b V v (F.d (b l)) := by
  have h := DifferentialGradedModule.absKoszulSign_apply_coe V p ⟨v, hv⟩
  simp only at h
  rw [coordsD, Finsupp.lsum_single, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.flip_apply, h, map_zsmul, LinearMap.smul_apply]
  rfl

/-- The differential of the coordinates of $v\otimes f$ is that of
$dv\otimes f+(-1)^{|v|}v\otimes df$. -/
theorem coordsD_tensorCoords (hb : ∀ l, b l ∈ F.grading (deg l)) {p : ℤ} {v : V.M}
    (hv : v ∈ V.grading p) (f : F.M) :
    coordsD b V (tensorCoords b V v f) = tensorCoords b V (V.d v) f +
      (p.negOnePow : ℤ) • tensorCoords b V v (F.d f) := by
  rw [← b.linearCombination_repr f]
  induction b.repr f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, hf, hf', smul_add]; abel
  | single l a =>
    rw [Finsupp.linearCombination_single]
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp
    | add a a' ha ha' => simp only [add_smul, map_add, ha, ha', smul_add]; abel
    | @homogeneous q a =>
      have hva := V.smul_mem p q v a hv a.2
      rw [tensorCoords_smul, tensorCoords_basis, coordsD_single b V l hva, V.leibniz p q v a hv a.2,
        F.leibniz q (deg l) a (b l) a.2 (hb l), tensorCoords_smul, tensorCoords_basis, map_add,
        tensorCoords_smul, tensorCoords_basis, map_zsmul, tensorCoords_smul, smul_add, smul_smul,
        Finsupp.single_add, ← Finsupp.smul_single (p.negOnePow : ℤ), Int.negOnePow_add,
        Units.val_mul, add_assoc]

/-- The differential of $V\otimes_AF$ in coordinates has square zero. -/
theorem coordsD_coordsD (hb : ∀ l, b l ∈ F.grading (deg l)) (c : Λ →₀ V.M) :
    coordsD b V (coordsD b V c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', add_zero]
  | single l v =>
    induction v using DirectSum.Decomposition.inductionOn V.grading with
    | zero => simp
    | add v v' hv hv' => rw [Finsupp.single_add, map_add, map_add, hv, hv', add_zero]
    | @homogeneous p v =>
      have hd : V.d (V.d v) = 0 := LinearMap.congr_fun V.d_comp_d _
      have hd' : F.d (F.d (b l)) = 0 := LinearMap.congr_fun F.d_comp_d _
      rw [← tensorCoords_basis b V, coordsD_tensorCoords b V hb v.2, map_add, map_zsmul,
        coordsD_tensorCoords b V hb (V.d_mem p v v.2), coordsD_tensorCoords b V hb v.2, hd, hd',
        map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero, zero_add,
        Int.negOnePow_succ, Units.val_neg, neg_smul, neg_add_cancel]

/-! ### The graded pieces -/

/-- The elements of degree `n` of $V\otimes_AF$ in coordinates: the coordinate at $e_\lambda$ has
degree $n-|e_\lambda|$. -/
def coordsGrading (deg : Λ → ℤ) (n : ℤ) : Submodule R (Λ →₀ V.M) where
  carrier := {c | ∀ l, c l ∈ V.grading (n - deg l)}
  add_mem' hc hc' l := add_mem (hc l) (hc' l)
  zero_mem' _ := zero_mem _
  smul_mem' r _ hc l := Submodule.smul_mem _ r (hc l)

variable {V}

/-- The coordinate at $e_\lambda$ of an element of degree `n` has degree $n-|e_\lambda|$. -/
theorem mem_coordsGrading_iff {n : ℤ} {c : Λ →₀ V.M} :
    c ∈ coordsGrading V deg n ↔ ∀ l, c l ∈ V.grading (n - deg l) :=
  Iff.rfl

/-- If each $e_\lambda$ is homogeneous of degree `deg λ`, then $v\otimes f$ has degree $p+q$ in
coordinates, for `v` homogeneous of degree `p` and `f` homogeneous of degree `q`. -/
theorem tensorCoords_mem (hb : ∀ l, b l ∈ F.grading (deg l)) {p q : ℤ} {v : V.M}
    (hv : v ∈ V.grading p) {f : F.M} (hf : f ∈ F.grading q) :
    tensorCoords b V v f ∈ coordsGrading V deg (p + q) := fun l ↦ by
  have := V.smul_mem p (q - deg l) v _ hv (repr_mem_grading b hb hf l)
  rwa [← add_sub_assoc] at this

/-- An element of degree `n` is a sum of elements of degree `n` with one nonzero coordinate. -/
theorem coords_induction {n : ℤ} {p : (Λ →₀ V.M) → Prop} {c : Λ →₀ V.M}
    (hc : c ∈ coordsGrading V deg n) (h0 : p 0) (hadd : ∀ c c', p c → p c' → p (c + c'))
    (hsingle : ∀ l ∈ c.support, ∀ v ∈ V.grading (n - deg l), p (Finsupp.single l v)) : p c := by
  rw [← c.sum_single, Finsupp.sum]
  exact Finset.sum_induction _ p hadd h0 fun l hl ↦ hsingle l hl _ (hc l)

/-- If each $e_\lambda$ is homogeneous of degree `deg λ`, the differential of $V\otimes_AF$ in
coordinates maps the elements of degree `n` to elements of degree `n + 1`. -/
theorem coordsD_mem (hb : ∀ l, b l ∈ F.grading (deg l)) {n : ℤ} {c : Λ →₀ V.M}
    (hc : c ∈ coordsGrading V deg n) : coordsD b V c ∈ coordsGrading V deg (n + 1) := by
  classical
  refine coords_induction (p := fun c ↦ coordsD b V c ∈ coordsGrading V deg (n + 1)) hc
    (by rw [map_zero]; exact zero_mem _) (fun c c' h h' ↦ by rw [map_add]; exact add_mem h h')
    fun l _ v hv ↦ ?_
  rw [coordsD_single b V l hv]
  refine add_mem (fun m ↦ ?_) (zsmul_mem ?_ _)
  · rw [Finsupp.single_apply]
    split_ifs with h
    · have := V.d_mem _ v hv
      rwa [← h, show n + 1 - deg l = n - deg l + 1 by ring]
    · exact zero_mem _
  · have := tensorCoords_mem b hb hv (F.d_mem _ _ (hb l))
    rwa [show n - deg l + (deg l + 1) = n + 1 by ring] at this

end DifferentialGraded.LeftModule
