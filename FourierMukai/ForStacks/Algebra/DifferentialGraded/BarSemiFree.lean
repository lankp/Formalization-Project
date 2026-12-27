/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.LinearAlgebra.Finsupp.VectorSpace
public import FourierMukai.ForStacks.Algebra.DifferentialGraded.BarConstruction
public import FourierMukai.ForStacks.Algebra.DifferentialGraded.LeftSemiFreeTensor
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Free

/-!
# The bar construction is semi-free

Let `A` be a differential graded algebra over a commutative ring `R`, zero in negative homological
degrees, and `U` a left differential graded `A`-module, zero in negative homological degrees, such
that the modules $\widetilde A_i$, for $\widetilde A=\operatorname{Coker}(R\to A)$, and $U_i$ are
free over `R`.  Then the bar construction $B(A,U)$ is a semi-free `A`-module, and for a right
differential graded `A`-module `V` there is an isomorphism of complexes, natural in `V`,
$$V\otimes_AB(A,U)\cong
  \bigoplus_{p\ge0}V\otimes_R(\Sigma\widetilde A)^{\otimes p}\otimes_RU,\qquad
  v\otimes(a\otimes y)\mapsto va\otimes y.$$
Hence the complex on the right takes quasi-isomorphisms $V\to V'$ to quasi-isomorphisms.

## Main definitions

* `DifferentialGraded.HasHomogeneousBasis`: graded modules with a basis of homogeneous elements.
* `DifferentialGraded.LeftModule.barComplex`: the complex
  $\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$.
* `DifferentialGraded.LeftModule.tensorBarIso`: the isomorphism.

## Main results

* `DifferentialGraded.LeftModule.isSemiFree_bar`: the bar construction is semi-free.
* `DifferentialGraded.LeftModule.tensorMapRight_tensorBarIso_hom`: the isomorphism is natural.
* `DifferentialGraded.LeftModule.quasiIso_barComplexMap`: quasi-isomorphisms are preserved.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 3.1.4 and the proof of
  Theorem 3.1.1.

## Tags

bar construction, semi-free module, tensor product
-/

@[expose] public section

universe u

open CategoryTheory DirectSum DifferentialGradedAlgebra DifferentialGradedModule
open scoped TensorProduct

namespace DifferentialGraded

variable {R : Type u} [CommRing R]

/-- A graded module has a basis of homogeneous elements. -/
def HasHomogeneousBasis {M : Type u} [AddCommGroup M] [Module R M] (ℳ : ℤ → Submodule R M) :
    Prop :=
  ∃ (Λ : Type u) (deg : Λ → ℤ) (c : Module.Basis Λ R M), ∀ l, c l ∈ ℳ (deg l)

/-- A graded module with free graded pieces has a basis of homogeneous elements. -/
theorem hasHomogeneousBasis_of_free {M : Type u} [AddCommGroup M] [Module R M]
    (ℳ : ℤ → Submodule R M) [Decomposition ℳ] [∀ n, Module.Free R (ℳ n)] :
    HasHomogeneousBasis ℳ := by
  have h := DirectSum.Decomposition.isInternal ℳ
  let v (n : ℤ) := Module.Free.chooseBasis R (ℳ n)
  exact ⟨_, Sigma.fst, h.collectedBasis v, h.collectedBasis_mem v⟩

/-- The coordinates of a homogeneous element in a basis of homogeneous elements vanish at the basis
elements of other degrees. -/
theorem repr_eq_zero_of_mem {M : Type u} [AddCommGroup M] [Module R M] {ℳ : ℤ → Submodule R M}
    [Decomposition ℳ] {Λ : Type u} {deg : Λ → ℤ} (c : Module.Basis Λ R M)
    (hc : ∀ l, c l ∈ ℳ (deg l)) {q : ℤ} {y : M} (hy : y ∈ ℳ q) {l : Λ} (hl : deg l ≠ q) :
    c.repr y l = 0 := by
  classical
  let P : M →ₗ[R] M := (ℳ q).subtype ∘ₗ DirectSum.component R ℤ (fun q ↦ ℳ q) q ∘ₗ
    (DirectSum.decomposeLinearEquiv ℳ).toLinearMap
  have hP : P y = y := DirectSum.decompose_of_mem_same ℳ hy
  have hPc : (Finsupp.lapply l ∘ₗ c.repr.toLinearMap ∘ₗ P : M →ₗ[R] R) = 0 := c.ext fun m ↦ by
    have hm : P (c m) = if deg m = q then c m else 0 := by
      split_ifs with h
      · exact DirectSum.decompose_of_mem_same ℳ (h ▸ hc m)
      · exact DirectSum.decompose_of_mem_ne ℳ (hc m) h
    simp only [LinearMap.comp_apply, hm, LinearEquiv.coe_coe, Finsupp.lapply_apply,
      LinearMap.zero_apply]
    split_ifs with h
    · rw [c.repr_self, Finsupp.single_eq_of_ne]
      rintro rfl
      exact hl h
    · simp
  have := LinearMap.congr_fun hPc y
  simpa [hP] using this

namespace LeftModule

variable {A : DifferentialGradedAlgebra.{u, u} R}

/-- The complex $\widetilde A$ has a basis of homogeneous elements if its terms are free. -/
theorem hasHomogeneousBasis_unitCokernel [∀ n, Module.Free R ((unitCokernel A).grading n)] :
    HasHomogeneousBasis (unitCokernel A).grading :=
  letI := (unitCokernel A).decomposition
  hasHomogeneousBasis_of_free (unitCokernel A).grading

/-- The module $\Sigma\widetilde A\otimes_RY$ has a basis of homogeneous elements if $\widetilde A$
and `Y` do. -/
theorem hasHomogeneousBasis_barStage {Y : LeftModule A}
    (hA : HasHomogeneousBasis (unitCokernel A).grading) (hY : HasHomogeneousBasis Y.grading) :
    HasHomogeneousBasis (barStage Y).grading := by
  obtain ⟨Λ, deg, c, hc⟩ := hA
  obtain ⟨Λ', deg', c', hc'⟩ := hY
  refine ⟨Λ × Λ', fun l ↦ deg l.1 - 1 + deg' l.2, c.tensorProduct c', fun l ↦ ?_⟩
  refine (congrArg (· ∈ (barStageBase Y).grading _) (c.tensorProduct_apply c' l.1 l.2)).mpr ?_
  refine absModTmul_mem ((unitCokernel A).shift 1) Y.toBase _ _ _ _ ?_ (hc' l.2)
  rw [shift_grading, sub_add_cancel]
  exact hc l.1

/-- The module $(\Sigma\widetilde A)^{\otimes p}\otimes_RU$ has a basis of homogeneous elements if
$\widetilde A$ and `U` do. -/
theorem hasHomogeneousBasis_barStages {U : LeftModule A}
    (hA : HasHomogeneousBasis (unitCokernel A).grading) (hU : HasHomogeneousBasis U.grading)
    (p : ℕ) : HasHomogeneousBasis (barStages U p).grading := by
  induction p with
  | zero => exact hU
  | succ p ih => exact hasHomogeneousBasis_barStage hA ih

/-- The basis $1\otimes y_\lambda$ of the bar construction $B(A,U)$ over `A`, for bases
$\{y_\lambda\}$ of the modules $(\Sigma\widetilde A)^{\otimes p}\otimes U$. -/
noncomputable def barBasis {U : LeftModule A} {Λ : ℕ → Type u}
    (c : ∀ p, Module.Basis (Λ p) R (barStages U p).M) :
    Module.Basis (Σ p : ULift.{u} ℕ, Λ p.down) A.A (bar U).M :=
  DFinsupp.basis (M := fun p : ULift.{u} ℕ ↦ A.A ⊗[R] (barStages U p.down).M)
    fun p ↦ Algebra.TensorProduct.basis A.A (c p.down)

/-- For bases $(y_{p,\lambda})_\lambda$ of the modules $(\Sigma\widetilde A)^{\otimes p}\otimes U$
over `R`, the element of index $(p,\lambda)$ of the basis of $B(A,U)$ over `A` is
$1\otimes y_{p,\lambda}$. -/
theorem barBasis_apply {U : LeftModule A} {Λ : ℕ → Type u}
    (c : ∀ p, Module.Basis (Λ p) R (barStages U p).M) (l : Σ p : ULift.{u} ℕ, Λ p.down) :
    barBasis c l = barMk (regularModule A) U l.1.down ((1 : A.A) ⊗ₜ c l.1.down l.2) := by
  classical
  refine (DFinsupp.basis_apply _ _).trans ?_
  rw [Algebra.TensorProduct.basis_apply]
  exact DirectSum.single_eq_lof R l.1 _

/-- If the elements $y_{p,\lambda}$ of bases of the modules
$(\Sigma\widetilde A)^{\otimes p}\otimes U$ are homogeneous, then the element
$1\otimes y_{p,\lambda}$ of the basis of $B(A,U)$ over `A` is homogeneous of the same degree as
$y_{p,\lambda}$. -/
theorem barBasis_mem {U : LeftModule A} {Λ : ℕ → Type u} {deg : ∀ p, Λ p → ℤ}
    (c : ∀ p, Module.Basis (Λ p) R (barStages U p).M)
    (hc : ∀ p l, c p l ∈ (barStages U p).grading (deg p l)) (l : Σ p : ULift.{u} ℕ, Λ p.down) :
    barBasis c l ∈ (bar U).grading (deg l.1.down l.2) := by
  rw [barBasis_apply]
  have h := absModTmul_mem (regularModule A) (barStages U l.1.down).toBase 0 _ (1 : A.A) _
    SetLike.GradedOne.one_mem (hc l.1.down l.2)
  rw [zero_add] at h
  exact barMk_mem _ U h

/-! ### The product $V\otimes_AB(A,U)$ -/

section Comparison

variable {V : DifferentialGradedModule.{u, u, u} A} {U : LeftModule A} {Λ : ℕ → Type u}
  {deg : ∀ p, Λ p → ℤ} (c : ∀ p, Module.Basis (Λ p) R (barStages U p).M)

/-- The linear map $a\mapsto va$. -/
noncomputable def orbitMap (v : V.M) : A.A →ₗ[R] V.M :=
  (Algebra.lsmul R R V.M).toLinearMap.flip v ∘ₗ (MulOpposite.opLinearEquiv R).toLinearMap

/-- The map $A\to V$ given by an element `v` of a right `A`-module `V` sends `a` to `va`. -/
theorem orbitMap_apply (v : V.M) (a : A.A) : orbitMap v a = MulOpposite.op a • v :=
  rfl

/-- The linear map $a\otimes y\mapsto va\otimes y$ from $B(A,U)$ to
$\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$. -/
noncomputable def barInsert (U : LeftModule A) (v : V.M) :
    BarCarrier (regularModule A) U →ₗ[R] BarCarrier V U :=
  DirectSum.toModule R (ULift.{u} ℕ) _ fun p ↦
    barMk V U p.down ∘ₗ (orbitMap v).rTensor (barStages U p.down).M

/-- For `v` in a right differential graded `A`-module `V`, the map
$B(A,U)\to\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$ given by `v` sends
$a\otimes y$ in the `p`-th summand to $va\otimes y$ in the `p`-th summand. -/
theorem barInsert_barMk (v : V.M) (p : ℕ) (a : A.A) (y : (barStages U p).M) :
    barInsert U v (barMk (regularModule A) U p (a ⊗ₜ y)) =
      barMk V U p ((MulOpposite.op a • v) ⊗ₜ y) :=
  DirectSum.toModule_lof R (⟨p⟩ : ULift.{u} ℕ) _

private theorem barInsert_smul (r : R) (v : V.M) (x : BarCarrier (regularModule A) U) :
    barInsert U (r • v) x = r • barInsert U v x := by
  refine LinearMap.congr_fun (f := barInsert U (r • v)) (g := r • barInsert U v)
    (barCarrier_regular_ext fun p a y ↦ ?_) x
  rw [LinearMap.smul_apply, barInsert_barMk, barInsert_barMk, smul_comm, ← TensorProduct.smul_tmul',
    map_smul]

/-- The part $\partial''$ of the differential of $v\otimes w$ is the image of that of $1\otimes w$
under $a\otimes y\mapsto(-1)^{|v|}va\otimes y$. -/
theorem barD''_eq_barInsert (v : V.M) (p : ℕ) (w : (barStages U p).M) :
    barD'' V U (barMk V U p (v ⊗ₜ w)) = barInsert U (absKoszulSign V v)
      (barD'' (regularModule A) U (barMk (regularModule A) U p ((1 : A.A) ⊗ₜ w))) := by
  rcases p with _ | p
  · rw [barD''_barMk_zero, barD''_barMk_zero, map_zero]
  · rw [barD''_barMk_succ, barD''_barMk_succ]
    refine LinearMap.congr_fun
      (f := barMk V U p ∘ₗ stagesBoundary V U p ∘ₗ TensorProduct.mk R V.M _ v)
      (g := barInsert U (absKoszulSign V v) ∘ₗ barMk (regularModule A) U p ∘ₗ
        stagesBoundary (regularModule A) U p ∘ₗ TensorProduct.mk R A.A _ 1)
      (stages_ext fun a y ↦ ?_) w
    refine (congrArg (barMk V U p) (stagesBoundary_tmul V U p v a y)).trans ?_
    refine Eq.trans ?_ (congrArg (fun z ↦ barInsert U (absKoszulSign V v)
      (barMk (regularModule A) U p z)) (stagesBoundary_regular_tmul U p 1 a y)).symm
    rw [signMap_one, one_mul, map_sub, map_sub, map_sub, barInsert_barMk, barInsert_barMk,
      MulOpposite.op_one, one_smul]

variable (V) in
/-- The bijection $(v_{p,\lambda})\mapsto\sum v_{p,\lambda}\otimes y_{p,\lambda}$ from the
coordinates of $V\otimes_AB(A,U)$ to
$\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$. -/
noncomputable def coordsEquivBar :
    ((Σ p : ULift.{u} ℕ, Λ p.down) →₀ V.M) ≃ₗ[R] BarCarrier V U :=
  haveI (p : ℕ) : DecidableEq (Λ p) := Classical.decEq _
  (sigmaFinsuppLequivDFinsupp R).trans
    (DFinsupp.mapRange.linearEquiv fun p : ULift.{u} ℕ ↦
      (TensorProduct.equivFinsuppOfBasisRight (M := V.M) (c p.down)).symm)

/-- For bases $(y_{p,\lambda})_\lambda$ of the modules $(\Sigma\widetilde A)^{\otimes p}\otimes U$,
the bijection from coordinates to $\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$
sends the family with the single coordinate `v` at $(p,\lambda)$ to $v\otimes y_{p,\lambda}$. -/
theorem coordsEquivBar_single (l : Σ p : ULift.{u} ℕ, Λ p.down) (v : V.M) :
    coordsEquivBar V c (Finsupp.single l v) = barMk V U l.1.down (v ⊗ₜ c l.1.down l.2) := by
  classical
  refine (congrArg (DFinsupp.mapRange.linearEquiv fun p : ULift.{u} ℕ ↦
      (TensorProduct.equivFinsuppOfBasisRight (M := V.M) (c p.down)).symm)
      (sigmaFinsuppEquivDFinsupp_single l v)).trans ?_
  rw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single]
  refine (congrArg (DFinsupp.single l.1)
    ((TensorProduct.equivFinsuppOfBasisRight_symm_apply _ _).trans
      (Finsupp.sum_single_index (TensorProduct.zero_tmul _ _)))).trans ?_
  exact DirectSum.single_eq_lof R l.1 _

/-- The coordinates of $v\otimes x$ correspond to $vx$. -/
theorem coordsEquivBar_tensorCoords (v : V.M) (x : (bar U).M) :
    coordsEquivBar V c (tensorCoords (F := bar U) (barBasis c) V v x) = barInsert U v x := by
  refine LinearMap.congr_fun (f := (coordsEquivBar V c).toLinearMap ∘ₗ
    tensorCoords (F := bar U) (barBasis c) V v) (g := barInsert U v)
    (barCarrier_ext fun p y ↦ ?_) x
  refine LinearMap.congr_fun (f := (coordsEquivBar V c).toLinearMap ∘ₗ
    tensorCoords (F := bar U) (barBasis c) V v ∘ₗ barMk (regularModule A) U p)
    (g := barInsert U v ∘ₗ barMk (regularModule A) U p) (TensorProduct.ext
      (LinearMap.ext fun a ↦ (c p).ext fun l ↦ ?_)) y
  have h : barMk (regularModule A) U p (a ⊗ₜ c p l) = a • barBasis c ⟨⟨p⟩, l⟩ := by
    rw [barBasis_apply]
    refine Eq.trans ?_ (smul_barMk U p a _).symm
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine Eq.trans ?_ (barInsert_barMk v p a (c p l)).symm
  refine (congrArg (fun z ↦ coordsEquivBar V c (tensorCoords (F := bar U) (barBasis c) V v z))
    h).trans ?_
  rw [tensorCoords_smul, tensorCoords_basis, coordsEquivBar_single]

/-- The differential of a basis element of the bar construction. -/
private theorem bar_d_barBasis (p : ℕ) (l : Λ p) :
    (bar U).d (barBasis c ⟨⟨p⟩, l⟩) =
      barMk (regularModule A) U p ((1 : A.A) ⊗ₜ (barStages U p).d (c p l)) +
        barD'' (regularModule A) U (barMk (regularModule A) U p ((1 : A.A) ⊗ₜ c p l)) := by
  rw [barBasis_apply]
  refine (barD_barMk (regularModule A) U p _).trans (congrArg (· + _) ?_)
  refine congrArg (barMk (regularModule A) U p)
    ((tensorD_regular_tmul (barStages U p) 1 (c p l)).trans ?_)
  rw [d_one, TensorProduct.zero_tmul, zero_add, signMap_one]

/-- The bijection commutes with the differentials. -/
theorem coordsEquivBar_coordsD (z : (Σ p : ULift.{u} ℕ, Λ p.down) →₀ V.M) :
    coordsEquivBar V c (coordsD (F := bar U) (barBasis c) V z) =
      barD V U (coordsEquivBar V c z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | single l v =>
    induction v using DirectSum.Decomposition.inductionOn V.grading with
    | zero => simp
    | add v v' hv hv' => simp only [Finsupp.single_add, map_add, hv, hv']
    | @homogeneous q v =>
      obtain ⟨⟨p⟩, l⟩ := l
      have hs := absKoszulSign_of_mem v.2
      rw [coordsD_single _ V _ v.2, map_add, map_zsmul, coordsEquivBar_tensorCoords,
        coordsEquivBar_single, coordsEquivBar_single, barD_barMk, barD''_eq_barInsert, tensorD_tmul,
        map_add, hs, ← TensorProduct.smul_tmul', map_zsmul, add_assoc]
      refine congrArg₂ (· + ·) rfl ?_
      refine (congrArg (fun z ↦ (q.negOnePow : ℤ) • barInsert U v.1 z)
        (bar_d_barBasis c p l)).trans ?_
      rw [map_add, barInsert_barMk, MulOpposite.op_one, one_smul, smul_add]
      refine congrArg₂ (· + ·) rfl ?_
      rcases Int.units_eq_one_or q.negOnePow with h | h
      · simp only [h, Units.val_one, one_smul]
      · have hn := barInsert_smul (-1 : R) v.1
          (barD'' (regularModule A) U (barMk (regularModule A) U p ((1 : A.A) ⊗ₜ c p l)))
        rw [neg_one_smul] at hn
        simp only [h, Units.val_neg, Units.val_one, neg_smul, one_smul]
        exact (hn.trans (neg_one_smul R _)).symm

/-- The bijection maps the elements of degree `n` to elements of degree `n`. -/
theorem coordsEquivBar_mem (hc : ∀ p l, c p l ∈ (barStages U p).grading (deg p l)) {n : ℤ}
    {z : (Σ p : ULift.{u} ℕ, Λ p.down) →₀ V.M}
    (hz : z ∈ coordsGrading V (fun l ↦ deg l.1.down l.2) n) :
    coordsEquivBar V c z ∈ barGrading V U n := by
  refine coords_induction (p := fun z ↦ coordsEquivBar V c z ∈ barGrading V U n) hz
    (by rw [map_zero]; exact zero_mem _) (fun z z' h h' ↦ by rw [map_add]; exact add_mem h h')
    fun l _ v hv ↦ ?_
  rw [coordsEquivBar_single]
  refine barMk_mem V U ?_
  have h := absModTmul_mem V (barStages U l.1.down).toBase _ _ v _ hv (hc l.1.down l.2)
  rwa [sub_add_cancel] at h

/-- The coordinates of an element of degree `n` are of degree `n`. -/
theorem coordsEquivBar_symm_mem (hc : ∀ p l, c p l ∈ (barStages U p).grading (deg p l)) {n : ℤ}
    {x : BarCarrier V U} (hx : x ∈ barGrading V U n) :
    (coordsEquivBar V c).symm x ∈ coordsGrading V (fun l ↦ deg l.1.down l.2) n := by
  classical
  refine barGrading_le_comap (f := (coordsEquivBar V c).symm.toLinearMap)
    (S := coordsGrading V (fun l ↦ deg l.1.down l.2) n) (fun p i j v y hv hy hij ↦ ?_) hx
  subst hij
  have h : v ⊗ₜ[R] y = ∑ l ∈ ((c p).repr y).support,
      ((c p).repr y l • v) ⊗ₜ[R] c p l := by
    conv_lhs => rw [← (c p).linearCombination_repr y, Finsupp.linearCombination_apply,
      Finsupp.sum, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (TensorProduct.smul_tmul _ _ _).symm
  have h' : (coordsEquivBar V c).symm (barMk V U p (v ⊗ₜ[R] y)) =
      ∑ l ∈ ((c p).repr y).support, Finsupp.single ⟨⟨p⟩, l⟩ ((c p).repr y l • v) := by
    rw [LinearEquiv.symm_apply_eq, map_sum, h, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (coordsEquivBar_single c ⟨⟨p⟩, l⟩ _).symm
  refine h'.symm ▸ Submodule.sum_mem _ fun l hl ↦ mem_coordsGrading_iff.2 fun m ↦ ?_
  rw [Finsupp.single_apply]
  split_ifs with hm
  · subst hm
    have hj : deg p l = j := by
      by_contra hj
      exact Finsupp.mem_support_iff.1 hl (repr_eq_zero_of_mem (c p) (hc p) hy hj)
    change _ ∈ V.grading (i + j - deg p l)
    rw [hj, add_sub_cancel_right]
    exact Submodule.smul_mem _ _ hv
  · exact zero_mem _

end Comparison

/-! ### The complex of the bar construction -/

variable (V V' : DifferentialGradedModule.{u, u, u} A) (U : LeftModule A)

/-- The complex $\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$. -/
noncomputable def barComplex : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.ofEndomorphism (barD V U) (barGrading V U) (fun _ _ hx ↦ barD_mem V U hx)
    fun _ x _ ↦ barD_barD V U x

variable {V V'}

/-- The map on $\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$ which a
homomorphism $\beta\colon V\to V'$ induces. -/
noncomputable def barMap (β : V ⟶ V') : BarCarrier V U →ₗ[R] BarCarrier V' U :=
  DirectSum.toModule R (ULift.{u} ℕ) _ fun p ↦
    barMk V' U p.down ∘ₗ β.toFun.rTensor (barStages U p.down).M

/-- The map on $\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$ induced by a
homomorphism $\beta\colon V\to V'$ is $\beta\otimes\operatorname{id}$ on each summand. -/
theorem barMap_barMk (β : V ⟶ V') (p : ℕ) (x : V.M ⊗[R] (barStages U p).M) :
    barMap U β (barMk V U p x) = barMk V' U p (β.toFun.rTensor _ x) :=
  DirectSum.toModule_lof R (⟨p⟩ : ULift.{u} ℕ) _

/-- The map $\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes
U\to\bigoplus_pV'\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$ induced by a homomorphism
$\beta\colon V\to V'$ preserves degrees. -/
theorem barMap_mem (β : V ⟶ V') {n : ℤ} {x : BarCarrier V U} (hx : x ∈ barGrading V U n) :
    barMap U β x ∈ barGrading V' U n := by
  refine barGrading_le_comap (f := barMap U β) (S := barGrading V' U n)
    (fun p i j v y hv hy hij ↦ ?_) hx
  rw [barMap_barMk]
  exact barMk_mem V' U (hij ▸ absModTmul_mem V' (barStages U p).toBase i j _ y
    (β.map_grading i v hv) hy)

/-- The map $\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes
U\to\bigoplus_pV'\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$ induced by a homomorphism
$\beta\colon V\to V'$ commutes with the differentials. -/
theorem barMap_barD (β : V ⟶ V') (x : BarCarrier V U) :
    barMap U β (barD V U x) = barD V' U (barMap U β x) := by
  refine LinearMap.congr_fun (f := barMap U β ∘ₗ barD V U) (g := barD V' U ∘ₗ barMap U β)
    (barCarrier_ext fun p y ↦ ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, barMap_barMk, barD_barMk, barD_barMk, map_add,
    barMap_barMk]
  congr 1
  · congr 1
    refine LinearMap.congr_fun (f := β.toFun.rTensor _ ∘ₗ tensorD (barStages U p) V)
      (g := tensorD (barStages U p) V' ∘ₗ β.toFun.rTensor _) (TensorProduct.ext' fun v y ↦ ?_) y
    have hd : β.toFun (V.d v) = V'.d (β.toFun v) := LinearMap.congr_fun β.map_d v
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, tensorD_tmul, map_add,
      absKoszulSign_map, hd]
  · rcases p with _ | p
    · rw [barD''_barMk_zero, barD''_barMk_zero, map_zero]
    · rw [barD''_barMk_succ, barD''_barMk_succ, barMap_barMk]
      exact congrArg (barMk V' U p) (boundary_rTensor (barStages U p) β y).symm

/-- The morphism of complexes which a homomorphism $\beta\colon V\to V'$ induces. -/
noncomputable def barComplexMap (β : V ⟶ V') : barComplex V U ⟶ barComplex V' U :=
  CochainComplex.ofEndomorphismMap (barMap U β) (fun _ _ hx ↦ barMap_mem U β hx)
    fun _ x _ ↦ barMap_barD U β x

/-! ### The bar construction is semi-free -/

/-- The tensor product of two graded modules which vanish in positive degrees does so. -/
theorem absModGrading_eq_bot {S : Type u} [CommRing S] {B C : DifferentialGradedAlgebra.{u, u} S}
    (X : DifferentialGradedModule.{u, u, u} B) (Y : DifferentialGradedModule.{u, u, u} C)
    (hX : ∀ k : ℤ, 0 < k → X.grading k = ⊥) (hY : ∀ k : ℤ, 0 < k → Y.grading k = ⊥) (k : ℤ)
    (hk : 0 < k) : absModGrading X Y k = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  induction hx using Submodule.span_induction with
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul r x _ hx => rw [hx, smul_zero]
  | mem x hx =>
    obtain ⟨p, q, v, y, hv, hy, rfl, rfl⟩ := hx
    rcases lt_or_ge 0 p with hp | hp
    · rw [hX p hp, Submodule.mem_bot] at hv
      rw [hv, TensorProduct.zero_tmul]
    · rw [hY q (by lia), Submodule.mem_bot] at hy
      rw [hy, TensorProduct.tmul_zero]

variable {U} in
/-- The modules $(\Sigma\widetilde A)^{\otimes p}\otimes U$ vanish in positive degrees if `A` and
`U` do. -/
theorem barStages_grading_eq_bot (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥)
    (hU : ∀ k : ℤ, 0 < k → U.grading k = ⊥) (p : ℕ) (k : ℤ) (hk : 0 < k) :
    (barStages U p).grading k = ⊥ := by
  induction p generalizing k with
  | zero => exact hU k hk
  | succ p ih =>
    refine absModGrading_eq_bot ((unitCokernel A).shift 1) (barStages U p).toBase (fun k hk ↦ ?_)
      ih k hk
    rw [shift_grading]
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
    obtain ⟨a, ha, rfl⟩ := hx
    replace ha : a ∈ A.grading (k + 1) := ha
    rw [hA _ (by lia), Submodule.mem_bot] at ha
    rw [ha, map_zero]

variable {U} in
/-- If `A`, `U` and `V` are zero in positive degrees, then so is
$\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$. -/
theorem barGrading_eq_bot (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥)
    (hU : ∀ k : ℤ, 0 < k → U.grading k = ⊥) (hV : ∀ k : ℤ, 0 < k → V.grading k = ⊥) (k : ℤ)
    (hk : 0 < k) : barGrading V U k = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ DFinsupp.ext fun p ↦ ?_
  have hxp := mem_barGrading_iff.1 hx p
  rwa [absModGrading_eq_bot V (barStages U p.down).toBase hV
    (barStages_grading_eq_bot hA hU p.down) k hk, Submodule.mem_bot] at hxp

variable {U} in
/-- **The bar construction is semi-free**: "the DG module $B^Q(A,U)$ is semi-free over $A$"
([Avr98, proof of Theorem 3.1.1]), if the modules $\widetilde A_i$ and $U_i$ are free over the
ground ring. -/
theorem isSemiFree_bar [∀ n, Module.Free R ((unitCokernel A).grading n)]
    [∀ n, Module.Free R (U.grading n)] (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥)
    (hU : ∀ k : ℤ, 0 < k → U.grading k = ⊥) : (bar U).IsSemiFree := by
  choose Λ deg c hc using hasHomogeneousBasis_barStages (U := U)
    hasHomogeneousBasis_unitCokernel (hasHomogeneousBasis_of_free U.grading)
  exact ⟨⟨0, barGrading_eq_bot (V := regularModule A) hA hU hA⟩, _, _, barBasis c,
    barBasis_mem c hc⟩

/-! ### The isomorphism -/

section Iso

variable {U : LeftModule A} {Λ : ℕ → Type u} {deg : ∀ p, Λ p → ℤ}
  (c : ∀ p, Module.Basis (Λ p) R (barStages U p).M)
  (hc : ∀ p l, c p l ∈ (barStages U p).grading (deg p l))

variable (V) in
/-- The complex $V\otimes_AB(A,U)$ in coordinates is isomorphic to
$\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$. -/
noncomputable def coordsComplexIsoBar :
    coordsComplex (F := bar U) (barBasis c) V (barBasis_mem c hc) ≅ barComplex V U where
  hom := CochainComplex.ofEndomorphismMap (coordsEquivBar V c).toLinearMap
    (fun _ _ hz ↦ coordsEquivBar_mem c hc hz) fun _ z _ ↦ coordsEquivBar_coordsD c z
  inv := CochainComplex.ofEndomorphismMap (coordsEquivBar V c).symm.toLinearMap
    (fun _ _ hx ↦ coordsEquivBar_symm_mem c hc hx) fun _ x _ ↦ by
      refine (coordsEquivBar V c).injective (((coordsEquivBar V c).apply_symm_apply _).trans ?_)
      refine Eq.trans ?_ (coordsEquivBar_coordsD c _).symm
      exact congrArg (barD V U) ((coordsEquivBar V c).apply_symm_apply x).symm
  hom_inv_id := HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦
    Subtype.ext ((coordsEquivBar V c).symm_apply_apply z.1))
  inv_hom_id := HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
    Subtype.ext ((coordsEquivBar V c).apply_symm_apply x.1))

variable (V) in
/-- **The isomorphism** $V\otimes_AB(A,U)\cong
\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$, $v\otimes(a\otimes y)\mapsto
va\otimes y$. -/
noncomputable def tensorBarIso : tensorComplex V (bar U) ≅ barComplex V U :=
  haveI := isIso_toCoords (F := bar U) (V := V) (barBasis c) (barBasis_mem c hc)
  asIso (toCoords (F := bar U) (barBasis c) V (barBasis_mem c hc)) ≪≫ coordsComplexIsoBar V c hc

/-- The isomorphism $V\otimes_AB(A,U)\cong\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes
U$ sends $v\otimes x$, for homogeneous `v` and `x`, to the image of `x` under the map
$a\otimes y\mapsto va\otimes y$. -/
theorem tensorBarIso_hom_tmul {p q n : ℤ} (h : p + q = n) (v : V.grading p)
    (x : (bar U).grading q) :
    (show barGrading V U n from ((tensorBarIso V c hc).hom.f n).hom
      ((tensorTmul V (bar U)).map p q n h v x)).1 = barInsert U v.1 x.1 :=
  (congrArg (coordsEquivBar V c) (toCoords_tmul (F := bar U) (barBasis c) (barBasis_mem c hc) h v
    x)).trans (coordsEquivBar_tensorCoords c v.1 x.1)

/-- For a homomorphism $\beta\colon V\to V'$ and `v` in `V`, the composite of the map
$a\otimes y\mapsto va\otimes y$ on $B(A,U)$ with the map induced by $\beta$ is the map
$a\otimes y\mapsto\beta(v)a\otimes y$. -/
theorem barMap_barInsert (β : V ⟶ V') (v : V.M) (x : BarCarrier (regularModule A) U) :
    barMap U β (barInsert U v x) = barInsert U (β.toFun v) x := by
  refine LinearMap.congr_fun (f := barMap U β ∘ₗ barInsert U v) (g := barInsert U (β.toFun v))
    (barCarrier_regular_ext fun p a y ↦ ?_) x
  rw [LinearMap.comp_apply, barInsert_barMk, barMap_barMk, barInsert_barMk, LinearMap.rTensor_tmul,
    β.map_smul]

/-- The isomorphism is natural in `V`. -/
theorem tensorMapRight_tensorBarIso_hom (β : V ⟶ V') :
    tensorMapRight (bar U) β ≫ (tensorBarIso V' c hc).hom =
      (tensorBarIso V c hc).hom ≫ barComplexMap U β := by
  refine tensorComplex_hom_ext V (bar U) fun p q n h v x ↦ Subtype.ext ?_
  refine (congrArg (fun z ↦ (show barGrading V' U n from
    ((tensorBarIso V' c hc).hom.f n).hom z).1) (tensorMapRight_tmul (bar U) β h v x)).trans ?_
  refine (tensorBarIso_hom_tmul c hc h (β.gradedMap p v) x).trans ?_
  refine Eq.trans ?_ (congrArg (barMap U β) (tensorBarIso_hom_tmul c hc h v x)).symm
  exact (barMap_barInsert β v.1 x.1).symm

end Iso

variable {U} in
/-- A quasi-isomorphism $V\to V'$ induces a quasi-isomorphism of the complexes
$\bigoplus_pV\otimes(\Sigma\widetilde A)^{\otimes p}\otimes U$, by Proposition 1.3.2 of [Avr98] for
the semi-free module $B(A,U)$. -/
theorem quasiIso_barComplexMap [∀ n, Module.Free R ((unitCokernel A).grading n)]
    [∀ n, Module.Free R (U.grading n)] (hA : ∀ k : ℤ, 0 < k → A.grading k = ⊥)
    (hU : ∀ k : ℤ, 0 < k → U.grading k = ⊥) {β : V ⟶ V'}
    (hβ : DifferentialGradedModule.IsQuasiIsomorphism β) : QuasiIso (barComplexMap U β) := by
  choose Λ deg c hc using hasHomogeneousBasis_barStages (U := U)
    hasHomogeneousBasis_unitCokernel (hasHomogeneousBasis_of_free U.grading)
  have := isSemiFree_bar hA hU
  have := IsSemiFree.quasiIso_tensorMapRight (F := bar U) hA hβ
  have h : QuasiIso ((tensorBarIso V c hc).hom ≫ barComplexMap U β) := by
    rw [← tensorMapRight_tensorBarIso_hom]
    infer_instance
  exact (quasiIso_iff_comp_left (tensorBarIso V c hc).hom _).1 h

end LeftModule

end DifferentialGraded
