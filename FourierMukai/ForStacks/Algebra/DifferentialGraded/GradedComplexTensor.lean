/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.DifferentialGraded.SemiFreeComplex
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Quasi-isomorphisms and tensor products with complexes of projective modules

Let $P$ be a complex of projective modules over a commutative ring $Q$, zero in negative degrees,
and let $\theta : M \to N$ be a quasi-isomorphism of complexes of $Q$-modules.  Then
$\theta \otimes_Q P$ is a quasi-isomorphism.  If the $P_n$ are free, then $P$ is a semi-free
differential graded module over $Q$ and this is [Avr98, Proposition 1.3.2]; in general $P$ is a
direct summand of such a complex, with zero differential on the complement.

## Main definitions

* `DifferentialGraded.tensorGrade`: the elements of degree `n` of $M \otimes_Q P$.
* `DifferentialGraded.tensorDifferential`: the differential of $M \otimes_Q P$.

## Main results

* `DifferentialGraded.IsGradeQuasiIso.rTensor`: $\theta \otimes_Q P$ is a quasi-isomorphism.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 1.3.2.

## Tags

complex, tensor product, projective module, quasi-isomorphism
-/

@[expose] public section

open DirectSum
open scoped TensorProduct

universe u v v' w x

namespace DifferentialGraded

variable {Q : Type u} [CommRing Q] {M : Type v} [AddCommGroup M] [Module Q M]
  {N : Type v'} [AddCommGroup N] [Module Q N] {P : Type w} [AddCommGroup P] [Module Q P]
  {F : Type x} [AddCommGroup F] [Module Q F]

/-! ### The complex $M \otimes_Q P$ -/

section Tensor

variable (ℳ : ℕ → Submodule Q M) (𝒢 : ℕ → Submodule Q P)

/-- The elements of degree `n` of $M \otimes_Q P$: the sums of elements $m \otimes p$ with
$|m| + |p| = n$. -/
def tensorGrade (n : ℕ) : Submodule Q (M ⊗[Q] P) :=
  ⨆ p ∈ Finset.antidiagonal n, Submodule.map₂ (TensorProduct.mk Q M P) (ℳ p.1) (𝒢 p.2)

variable {ℳ 𝒢}

/-- For `m` of degree `i` and `p` of degree `j`, the element $m\otimes p$ of $M\otimes_QP$ has
degree $i+j$. -/
theorem tmul_mem_tensorGrade {i j n : ℕ} (h : i + j = n) {m : M} (hm : m ∈ ℳ i) {p : P}
    (hp : p ∈ 𝒢 j) : m ⊗ₜ[Q] p ∈ tensorGrade ℳ 𝒢 n :=
  Submodule.mem_iSup_of_mem (i, j) (Submodule.mem_iSup_of_mem (Finset.mem_antidiagonal.2 h)
    (Submodule.apply_mem_map₂ _ hm hp))

/-- A submodule of $M\otimes_QP$ that contains the elements $m\otimes p$ for all homogeneous `m` and
`p` with $|m|+|p|=n$ contains all elements of degree `n`. -/
theorem tensorGrade_le {n : ℕ} {T : Submodule Q (M ⊗[Q] P)}
    (h : ∀ i j, i + j = n → ∀ m ∈ ℳ i, ∀ p ∈ 𝒢 j, m ⊗ₜ[Q] p ∈ T) : tensorGrade ℳ 𝒢 n ≤ T :=
  iSup₂_le fun _ hij ↦ Submodule.map₂_le.2 fun m hm p hp ↦
    h _ _ (Finset.mem_antidiagonal.1 hij) m hm p hp

/-- The tensor product of two maps that preserve the degrees preserves the degrees. -/
theorem map_mem_tensorGrade {𝒩 : ℕ → Submodule Q N} {ℱ : ℕ → Submodule Q F} {f : M →ₗ[Q] N}
    (hf : ∀ n, ∀ m ∈ ℳ n, f m ∈ 𝒩 n) {g : P →ₗ[Q] F} (hg : ∀ n, ∀ p ∈ 𝒢 n, g p ∈ ℱ n) {n : ℕ}
    {y : M ⊗[Q] P} (hy : y ∈ tensorGrade ℳ 𝒢 n) :
    TensorProduct.map f g y ∈ tensorGrade 𝒩 ℱ n :=
  tensorGrade_le (T := (tensorGrade 𝒩 ℱ n).comap (TensorProduct.map f g))
    (fun i j h m hm p hp ↦ tmul_mem_tensorGrade h (hf i m hm) (hg j p hp)) hy

variable [Decomposition ℳ]

/-- A property of the elements of $M \otimes_Q P$ that is preserved by sums holds if it holds for
$m \otimes p$ with $m$ homogeneous. -/
theorem tensor_induction {p : M ⊗[Q] P → Prop} (hadd : ∀ y z, p y → p z → p (y + z))
    (h : ∀ i, ∀ m ∈ ℳ i, ∀ q : P, p (m ⊗ₜ q)) (y : M ⊗[Q] P) : p y := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => exact hadd y z hy hz
  | tmul m q =>
    induction m using Decomposition.inductionOn ℳ with
    | zero => exact h 0 0 (zero_mem _) q
    | add m m' hm hm' => rw [TensorProduct.add_tmul]; exact hadd _ _ hm hm'
    | homogeneous m => exact h _ m m.2 q

/-- Every element of $M \otimes_Q P$ is a sum of homogeneous elements. -/
theorem iSup_tensorGrade [Decomposition 𝒢] : ⨆ n, tensorGrade ℳ 𝒢 n = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  induction y using tensor_induction (ℳ := ℳ) with
  | hadd y z hy hz => exact add_mem (hy trivial) (hz trivial)
  | h i m hm p =>
    clear * - hm
    induction p using Decomposition.inductionOn 𝒢 with
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | add p p' hp hp' => rw [TensorProduct.tmul_add]; exact add_mem hp hp'
    | @homogeneous j p =>
      exact Submodule.mem_iSup_of_mem (i + j) (tmul_mem_tensorGrade rfl hm p.2)

/-- An injective map from $M \otimes_Q P$ to a graded module that preserves the degrees also
reflects them. -/
theorem mem_tensorGrade_iff [Decomposition 𝒢] {R : Type*} [CommRing R] {L : Type*}
    [AddCommGroup L] [Module R L] (ℒ : ℕ → Submodule R L) [Decomposition ℒ] {e : M ⊗[Q] P →+ L}
    (he : Function.Injective e)
    (h : ∀ i, ∀ m ∈ ℳ i, ∀ j, ∀ p ∈ 𝒢 j, e (m ⊗ₜ p) ∈ ℒ (i + j)) (n : ℕ) (y : M ⊗[Q] P) :
    e y ∈ ℒ n ↔ y ∈ tensorGrade ℳ 𝒢 n := by
  have hmem (k : ℕ) (z : M ⊗[Q] P) (hz : z ∈ tensorGrade ℳ 𝒢 k) : e z ∈ ℒ k := by
    let T : Submodule Q (M ⊗[Q] P) :=
      { carrier := {z | ∀ a : Q, e (a • z) ∈ ℒ k}
        add_mem' := fun hz hz' a ↦ by rw [smul_add, map_add]; exact add_mem (hz a) (hz' a)
        zero_mem' := fun a ↦ by rw [smul_zero, map_zero]; exact zero_mem _
        smul_mem' := fun a z hz b ↦ by rw [smul_smul]; exact hz _ }
    have hT : tensorGrade ℳ 𝒢 k ≤ T := tensorGrade_le fun i j hij m hm p hp a ↦ by
      rw [TensorProduct.smul_tmul']
      exact hij ▸ h i _ (Submodule.smul_mem _ a hm) j p hp
    exact one_smul Q z ▸ hT hz 1
  refine ⟨fun hy ↦ ?_, hmem n y⟩
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ y).1
    (iSup_tensorGrade (ℳ := ℳ) (𝒢 := 𝒢) ▸ Submodule.mem_top)
  have hn : e (c.sum fun _ z ↦ z) = e (c n) := by
    classical
    rw [← decompose_of_mem_same ℒ hy, Finsupp.sum, map_sum, decompose_sum, DirectSum.sum_apply,
      Submodule.coe_sum]
    refine (Finset.sum_eq_single n (fun k _ hk ↦ decompose_of_mem_ne ℒ (hmem k _ (hc k)) hk)
      fun hn ↦ ?_).trans (decompose_of_mem_same ℒ (hmem n _ (hc n)))
    rw [Finsupp.notMem_support_iff.1 hn, map_zero, decompose_zero, DirectSum.zero_apply,
      ZeroMemClass.coe_zero]
  rw [he hn]
  exact hc n

variable (ℳ) in
/-- The differential $m \otimes p \mapsto dm \otimes p + (-1)^{|m|} m \otimes dp$ of
$M \otimes_Q P$. -/
noncomputable def tensorDifferential (dM : M →ₗ[Q] M) (dP : P →ₗ[Q] P) :
    M ⊗[Q] P →ₗ[Q] M ⊗[Q] P :=
  dM.rTensor P + dP.lTensor M ∘ₗ (gradeSign ℳ).rTensor P

/-- The differential of $M\otimes_QP$ sends $m\otimes p$ to $dm\otimes p+(-1)^{|m|}m\otimes dp$. -/
theorem tensorDifferential_tmul (dM : M →ₗ[Q] M) (dP : P →ₗ[Q] P) (m : M) (p : P) :
    tensorDifferential ℳ dM dP (m ⊗ₜ p) = dM m ⊗ₜ p + gradeSign ℳ m ⊗ₜ dP p :=
  rfl

/-- The tensor product of two homomorphisms of complexes commutes with the differentials. -/
theorem map_tensorDifferential {𝒩 : ℕ → Submodule Q N} [Decomposition 𝒩] {dM : M →ₗ[Q] M}
    {dN : N →ₗ[Q] N} {dP : P →ₗ[Q] P} {dF : F →ₗ[Q] F} {f : M →ₗ[Q] N}
    (hf : ∀ n, ∀ m ∈ ℳ n, f m ∈ 𝒩 n) (hdf : ∀ m, f (dM m) = dN (f m)) {g : P →ₗ[Q] F}
    (hdg : ∀ p, g (dP p) = dF (g p)) (y : M ⊗[Q] P) :
    TensorProduct.map f g (tensorDifferential ℳ dM dP y) =
      tensorDifferential 𝒩 dN dF (TensorProduct.map f g y) := by
  induction y using tensor_induction (ℳ := ℳ) with
  | hadd y z hy hz => simp only [map_add, hy, hz]
  | h i m hm p =>
    rw [tensorDifferential_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, tensorDifferential_tmul, gradeSign_of_mem ℳ hm,
      gradeSign_of_mem 𝒩 (hf i m hm), map_smul, hdf, hdg]

end Tensor

/-! ### Transport and retracts -/

section Transport

variable {ℳ : ℕ → Submodule Q M} {dM : M →ₗ[Q] M} {𝒩 : ℕ → Submodule Q N} {dN : N →ₗ[Q] N}
  {θ : M →ₗ[Q] N} {M' : Type*} [AddCommGroup M'] [Module Q M'] {N' : Type*} [AddCommGroup N']
  [Module Q N'] {ℳ' : ℕ → Submodule Q M'} {dM' : M' →ₗ[Q] M'} {𝒩' : ℕ → Submodule Q N'}
  {dN' : N' →ₗ[Q] N'} {θ' : M' →ₗ[Q] N'}

/-- A retract of a quasi-isomorphism is a quasi-isomorphism. -/
theorem IsGradeQuasiIso.of_retract (h : IsGradeQuasiIso ℳ dM 𝒩 dN θ)
    {i : M' →ₗ[Q] M} {q : M →ₗ[Q] M'} {j : N' →ₗ[Q] N} {p : N →ₗ[Q] N'}
    (hi : ∀ n, ∀ m ∈ ℳ' n, i m ∈ ℳ n) (hq : ∀ n, ∀ m ∈ ℳ n, q m ∈ ℳ' n)
    (hj : ∀ n, ∀ m ∈ 𝒩' n, j m ∈ 𝒩 n) (hp : ∀ n, ∀ m ∈ 𝒩 n, p m ∈ 𝒩' n)
    (hdi : ∀ m, i (dM' m) = dM (i m)) (hdq : ∀ m, q (dM m) = dM' (q m))
    (hdj : ∀ m, j (dN' m) = dN (j m)) (hdp : ∀ m, p (dN m) = dN' (p m))
    (hqi : ∀ m, q (i m) = m) (hpj : ∀ m, p (j m) = m)
    (hθi : ∀ m, θ (i m) = j (θ' m)) (hθq : ∀ m, θ' (q m) = p (θ m)) :
    IsGradeQuasiIso ℳ' dM' 𝒩' dN' θ' where
  map_mem_grade n m hm := by
    rw [← hpj (θ' m), ← hθi]
    exact hp n _ (h.map_mem_grade n _ (hi n m hm))
  map_differential m := by
    rw [← hpj (θ' (dM' m)), ← hθi, hdi, h.map_differential, hdp, hθi, hpj]
  exists_differential_eq n m hm hdm y hy hdy := by
    obtain ⟨m', hm', hdm'⟩ := h.exists_differential_eq n (i m) (hi n m hm)
      (by rw [← hdi, hdm, map_zero]) (j y) (hj _ y hy) (by rw [← hdj, hdy, hθi])
    exact ⟨q m', hq _ m' hm', by rw [← hdq, hdm', hqi]⟩
  exists_map_add_differential n y hy hdy := by
    obtain ⟨m, hm, hdm, y', hy', hdy'⟩ := h.exists_map_add_differential n (j y) (hj n y hy)
      (by rw [← hdj, hdy, map_zero])
    exact ⟨q m, hq n m hm, by rw [← hdq, hdm, map_zero], p y', hp _ y' hy',
      by rw [← hdp, hdy', map_sub, hpj, hθq]⟩

end Transport

/-! ### The theorem -/

section Projective

variable {ℳ : ℕ → Submodule Q M} [Decomposition ℳ] {dM : M →ₗ[Q] M}
  {𝒩 : ℕ → Submodule Q N} [Decomposition 𝒩] {dN : N →ₗ[Q] N}

section Free

variable {Λ : Type x} (deg : Λ → ℕ)

variable (Q) in
/-- The elements of degree `n` of a free module with a basis of homogeneous elements. -/
def basisGrade (n : ℕ) : Submodule Q (Λ →₀ Q) where
  carrier := {c | ∀ l, deg l ≠ n → c l = 0}
  add_mem' hc hc' l hl := by rw [Finsupp.add_apply, hc l hl, hc' l hl, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r _ hc l hl := by rw [Finsupp.smul_apply, hc l hl, smul_zero]

/-- A multiple of the basis element of index $\lambda$ of a free graded module is homogeneous of
degree $\deg\lambda$. -/
theorem single_mem_basisGrade (l : Λ) (a : Q) :
    Finsupp.single l a ∈ basisGrade Q deg (deg l) := fun _ hl' ↦
  Finsupp.single_eq_of_ne fun h ↦ hl' (h ▸ rfl)

variable (Q) in
/-- The decomposition of an element of a free module into homogeneous elements. -/
noncomputable def basisDecompose : (Λ →₀ Q) →ₗ[Q] ⨁ n, basisGrade Q deg n :=
  Finsupp.lsum Q fun l ↦ DirectSum.lof Q ℕ (fun n ↦ basisGrade Q deg n) (deg l) ∘ₗ
    (Finsupp.lsingle l).codRestrict _ (single_mem_basisGrade deg l)

/-- The decomposition into homogeneous elements of a multiple of the basis element of index
$\lambda$ consists of this element alone, in degree $\deg\lambda$. -/
theorem basisDecompose_single (l : Λ) (a : Q) : basisDecompose Q deg (Finsupp.single l a) =
    DirectSum.lof Q ℕ (fun n ↦ basisGrade Q deg n) (deg l)
      ⟨Finsupp.single l a, single_mem_basisGrade deg l a⟩ := by
  rw [basisDecompose]
  exact Finsupp.lsum_single ..

/-- The component of degree `n` of an element `c` of a free graded module has the coordinate
$c_\lambda$ at $\lambda$ if $\deg\lambda=n$, and `0` otherwise. -/
theorem basisDecompose_apply (c : Λ →₀ Q) (n : ℕ) (l : Λ) :
    (basisDecompose Q deg c n : Λ →₀ Q) l = if deg l = n then c l else 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    rw [map_add, DirectSum.add_apply, Submodule.coe_add, Finsupp.add_apply, hc, hc',
      Finsupp.add_apply]
    split_ifs <;> simp
  | single l' a =>
    rw [basisDecompose_single, DirectSum.lof_eq_of]
    obtain rfl | h := eq_or_ne (deg l') n
    · rw [DirectSum.of_eq_same, Finsupp.single_apply]
      split_ifs with h h' h' <;> first | rfl | exact absurd (h ▸ rfl) h'
    · rw [DirectSum.of_eq_of_ne _ _ _ h.symm, Finsupp.single_apply]
      split_ifs with h₁ h₂ <;> first | rfl | exact absurd ((congrArg deg h₂).trans h₁) h

/-- The free module is the direct sum of the submodules `basisGrade Q deg n`. -/
noncomputable instance instDecompositionBasisGrade : Decomposition (basisGrade Q deg) :=
  Decomposition.ofLinearMap _ (basisDecompose Q deg)
    (Finsupp.lhom_ext fun l a ↦ by
      rw [LinearMap.comp_apply, basisDecompose_single]
      exact DirectSum.coeLinearMap_lof _ _ _)
    (DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun c ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
        LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of]
      refine DFinsupp.ext fun m ↦ Subtype.ext (Finsupp.ext fun l ↦ ?_)
      refine (basisDecompose_apply deg _ m l).trans ?_
      obtain rfl | h := eq_or_ne n m
      · rw [DirectSum.of_eq_same]
        split_ifs with hl
        · rfl
        · exact (c.2 l hl).symm
      · rw [DirectSum.of_eq_of_ne _ _ _ h.symm]
        split_ifs with hl
        · exact c.2 l fun h' ↦ h (h'.symm.trans hl)
        · rfl)

open scoped Classical in
/-- The coordinates of an element of $M \otimes_Q F$, for a free module $F$. -/
noncomputable def coordsEquiv (Λ : Type x) (M : Type v) [AddCommGroup M] [Module Q M] :
    M ⊗[Q] (Λ →₀ Q) ≃ₗ[Q] (Λ →₀ M) :=
  TensorProduct.equivFinsuppOfBasisRight Finsupp.basisSingleOne

open scoped Classical in
/-- For an element $c=(c_\lambda)$ of the free module on $\Lambda$, the coordinates of $m\otimes c$
are the elements $c_\lambda m$ of `M`. -/
theorem coordsEquiv_tmul (m : M) (c : Λ →₀ Q) :
    coordsEquiv Λ M (m ⊗ₜ c) = complexCoords Finsupp.basisSingleOne M c m :=
  TensorProduct.equivFinsuppOfBasisRight_apply_tmul _ m c

open scoped Classical in
/-- The element of $M\otimes_QQ^{(\Lambda)}$ with the single coordinate `m` at $\lambda$ is
$m\otimes e_\lambda$, for the basis element $e_\lambda$. -/
theorem coordsEquiv_symm_single (l : Λ) (m : M) :
    (coordsEquiv Λ M).symm (Finsupp.single l m) = m ⊗ₜ[Q] Finsupp.single l 1 := by
  refine (coordsEquiv Λ M).injective ?_
  rw [LinearEquiv.apply_symm_apply, coordsEquiv_tmul]
  refine Finsupp.ext fun l' ↦ ?_
  rw [complexCoords_apply, Finsupp.single_apply]
  refine Eq.trans ?_ (congrArg (· • m)
    (Finsupp.single_apply (a := l) (a' := l') (b := (1 : Q))).symm)
  split_ifs <;> simp

omit [Decomposition ℳ] in
/-- The coordinates of an element of degree `n` of $M\otimes_QF$, for a free graded module `F` with
basis elements $e_\lambda$, form a family of degree `n`: the coordinate at $\lambda$ has degree
$n-|e_\lambda|$, and it is zero if $|e_\lambda|>n$. -/
theorem coordsEquiv_mem {n : ℕ} {y : M ⊗[Q] (Λ →₀ Q)}
    (hy : y ∈ tensorGrade ℳ (basisGrade Q deg) n) :
    coordsEquiv Λ M y ∈ complexCoordsGrade deg ℳ n := by
  refine tensorGrade_le (T := (complexCoordsGrade deg ℳ n).comap (coordsEquiv Λ M).toLinearMap)
    (fun i j h m hm c hc l ↦ ?_) hy
  refine (congrArg (· ∈ (if deg l ≤ n then ℳ (n - deg l) else ⊥ : Submodule Q M))
    (DFunLike.congr_fun (coordsEquiv_tmul m c) l)).mpr ?_
  rw [complexCoords_apply]
  by_cases hl : deg l = j
  · rw [ite_eq_left (by lia), show n - deg l = i by lia]
    exact Submodule.smul_mem _ _ hm
  · rw [show Finsupp.basisSingleOne.repr c l = 0 from hc l hl, zero_smul]
    exact zero_mem _

omit [Decomposition ℳ] in
/-- Let `F` be a free graded module with basis elements $e_\lambda$. An element of $M\otimes_QF$ has
degree `n` if its coordinate at $\lambda$ has degree $n-|e_\lambda|$ for $|e_\lambda|\le n$ and is
zero for $|e_\lambda|>n$. -/
theorem coordsEquiv_symm_mem {n : ℕ} {c : Λ →₀ M} (hc : c ∈ complexCoordsGrade deg ℳ n) :
    (coordsEquiv Λ M).symm c ∈ tensorGrade ℳ (basisGrade Q deg) n := by
  rw [← c.sum_single, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun l hl ↦ ?_
  have h := hc l
  rw [coordsEquiv_symm_single]
  split_ifs at h with hn
  · exact tmul_mem_tensorGrade (Nat.sub_add_cancel hn) h (single_mem_basisGrade deg l 1)
  · exact absurd h (Finsupp.mem_support_iff.1 hl)

/-- For a free module `F` with an endomorphism $d_F$, the differential of $M\otimes_QF$ computed in
coordinates is the differential $m\otimes c\mapsto dm\otimes c+(-1)^{|m|}m\otimes d_Fc$. -/
theorem coordsEquiv_symm_complexCoordsD (dF : (Λ →₀ Q) →ₗ[Q] (Λ →₀ Q)) (c : Λ →₀ M) :
    (coordsEquiv Λ M).symm (complexCoordsD Finsupp.basisSingleOne dF ℳ dM c) =
      tensorDifferential ℳ dM dF ((coordsEquiv Λ M).symm c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c c' hc hc' => simp only [map_add, hc, hc']
  | single l m =>
    rw [complexCoordsD_single, map_add, coordsEquiv_symm_single, coordsEquiv_symm_single,
      tensorDifferential_tmul, ← coordsEquiv_tmul, LinearEquiv.symm_apply_apply,
      Finsupp.coe_basisSingleOne]

/-- For a linear map $\theta\colon M\to N$ and a free module `F`, the map
$\theta\otimes\operatorname{id}_F$ is given in coordinates by applying $\theta$ to each
coordinate. -/
theorem coordsEquiv_rTensor (θ : M →ₗ[Q] N) (y : M ⊗[Q] (Λ →₀ Q)) :
    coordsEquiv Λ N (θ.rTensor _ y) = Finsupp.mapRange.linearMap θ (coordsEquiv Λ M y) := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul m c =>
    rw [LinearMap.rTensor_tmul, coordsEquiv_tmul, coordsEquiv_tmul]
    exact Finsupp.ext fun l ↦ (map_smul θ _ m).symm

/-- **Proposition 1.3.2** of [Avr98] for a complex of free modules over a ring. -/
theorem IsGradeQuasiIso.rTensor_basisGrade (hℳ : IsGradedComplex ℳ dM)
    (h𝒩 : IsGradedComplex 𝒩 dN) {dF : (Λ →₀ Q) →ₗ[Q] (Λ →₀ Q)}
    (hF : IsGradedComplex (basisGrade Q deg) dF) {θ : M →ₗ[Q] N}
    (hθ : IsGradeQuasiIso ℳ dM 𝒩 dN θ) :
    IsGradeQuasiIso (tensorGrade ℳ (basisGrade Q deg)) (tensorDifferential ℳ dM dF)
      (tensorGrade 𝒩 (basisGrade Q deg)) (tensorDifferential 𝒩 dN dF) (θ.rTensor (Λ →₀ Q)) := by
  have h := hθ.mapRange_complexCoords hℳ h𝒩 Finsupp.basisSingleOne hF deg
    fun l ↦ Finsupp.coe_basisSingleOne (R := Q) ▸ single_mem_basisGrade deg l 1
  refine h.of_retract (i := (coordsEquiv Λ M).toLinearMap) (q := (coordsEquiv Λ M).symm.toLinearMap)
    (j := (coordsEquiv Λ N).toLinearMap) (p := (coordsEquiv Λ N).symm.toLinearMap)
    (fun _ _ ↦ coordsEquiv_mem deg) (fun _ _ ↦ coordsEquiv_symm_mem deg)
    (fun _ _ ↦ coordsEquiv_mem deg) (fun _ _ ↦ coordsEquiv_symm_mem deg)
    (fun y ↦ (coordsEquiv (Q := Q) Λ M).symm.injective ?_) (coordsEquiv_symm_complexCoordsD dF)
    (fun y ↦ (coordsEquiv (Q := Q) Λ N).symm.injective ?_) (coordsEquiv_symm_complexCoordsD dF)
    (coordsEquiv Λ M).symm_apply_apply (coordsEquiv Λ N).symm_apply_apply
    (fun y : M ⊗[Q] (Λ →₀ Q) ↦ (coordsEquiv_rTensor θ y).symm) fun c ↦
      (coordsEquiv (Q := Q) Λ N).injective ?_
  · simp only [LinearEquiv.coe_coe, coordsEquiv_symm_complexCoordsD, LinearEquiv.symm_apply_apply]
  · simp only [LinearEquiv.coe_coe, coordsEquiv_symm_complexCoordsD, LinearEquiv.symm_apply_apply]
  · simp only [LinearEquiv.coe_coe, coordsEquiv_rTensor, LinearEquiv.apply_symm_apply]

end Free

/-- The projection of the free module on the homogeneous elements has a section that preserves the
degrees, if the homogeneous components are projective. -/
private theorem exists_section_linearCombination {𝒢 : ℕ → Submodule Q P} [Decomposition 𝒢]
    (hP : ∀ n, Module.Projective Q (𝒢 n)) :
    ∃ i : P →ₗ[Q] ((Σ n, 𝒢 n) →₀ Q),
      (∀ n, ∀ p ∈ 𝒢 n, i p ∈ basisGrade Q (Sigma.fst : (Σ n, 𝒢 n) → ℕ) n) ∧
      ∀ p, Finsupp.linearCombination Q (fun l : Σ n, 𝒢 n ↦ (l.2 : P)) (i p) = p := by
  have hs (n : ℕ) := (Module.projective_def' (R := Q) (P := 𝒢 n)).1 (hP n)
  choose s hs using hs
  let i : P →ₗ[Q] ((Σ n, 𝒢 n) →₀ Q) := (DirectSum.toModule Q ℕ _ fun n ↦
    Finsupp.lmapDomain Q Q (Sigma.mk n) ∘ₗ s n) ∘ₗ (decomposeLinearEquiv 𝒢).toLinearMap
  have hi (n : ℕ) (p : 𝒢 n) : i p = Finsupp.mapDomain (Sigma.mk n) (s n p) := by
    simp [i]
  refine ⟨i, fun n p hp l hl ↦ ?_, fun p ↦ ?_⟩
  · rw [hi n ⟨p, hp⟩]
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨y, rfl⟩
    exact hl rfl
  · induction p using Decomposition.inductionOn 𝒢 with
    | zero => simp only [map_zero]
    | add p p' hp hp' => rw [map_add, map_add, hp, hp']
    | @homogeneous n p =>
      rw [hi]
      have h := congrArg Subtype.val (LinearMap.congr_fun (hs n) p)
      refine (Finsupp.linearCombination_mapDomain _ _ _).trans (Eq.trans ?_ h)
      exact (Finsupp.apply_linearCombination Q (𝒢 n).subtype id (s n p)).symm

/-- A complex of projective modules, zero in negative degrees, is a direct summand of a complex of
free modules. -/
theorem exists_retract_basisGrade {𝒢 : ℕ → Submodule Q P} [Decomposition 𝒢] {dP : P →ₗ[Q] P}
    (h𝒢 : IsGradedComplex 𝒢 dP) (hP : ∀ n, Module.Projective Q (𝒢 n)) :
    ∃ (Λ : Type w) (deg : Λ → ℕ) (dF : (Λ →₀ Q) →ₗ[Q] (Λ →₀ Q)) (i : P →ₗ[Q] (Λ →₀ Q))
      (q : (Λ →₀ Q) →ₗ[Q] P), IsGradedComplex (basisGrade Q deg) dF ∧
      (∀ n, ∀ p ∈ 𝒢 n, i p ∈ basisGrade Q deg n) ∧ (∀ n, ∀ c ∈ basisGrade Q deg n, q c ∈ 𝒢 n) ∧
      (∀ p, i (dP p) = dF (i p)) ∧ (∀ c, q (dF c) = dP (q c)) ∧ ∀ p, q (i p) = p := by
  let q : ((Σ n, 𝒢 n) →₀ Q) →ₗ[Q] P := Finsupp.linearCombination Q fun l ↦ (l.2 : P)
  obtain ⟨i, him, hqi⟩ := exists_section_linearCombination hP
  have hqm (n : ℕ) (c) (hc : c ∈ basisGrade Q (Sigma.fst : (Σ n, 𝒢 n) → ℕ) n) : q c ∈ 𝒢 n := by
    refine Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _ ?_
    obtain rfl : l.1 = n := by_contra fun h ↦ Finsupp.mem_support_iff.1 hl (hc l h)
    exact l.2.2
  refine ⟨_, Sigma.fst, i ∘ₗ dP ∘ₗ q, i, q, ⟨fun n c hc ↦ ?_, fun c hc ↦ ?_, fun c ↦ ?_⟩, him, hqm,
    fun p ↦ ?_, fun c ↦ hqi _, hqi⟩
  · exact him n _ (h𝒢.map_mem n _ (hqm _ c hc))
  · exact (congrArg i (h𝒢.map_grade_zero _ (hqm 0 c hc))).trans (map_zero i)
  · exact (congrArg (fun p ↦ i (dP p)) (hqi _)).trans
      ((congrArg i (h𝒢.map_map _)).trans (map_zero i))
  · exact (congrArg (fun p ↦ i (dP p)) (hqi p)).symm

private theorem map_id_map_id {i : P →ₗ[Q] F} {q : F →ₗ[Q] P} (h : ∀ p, q (i p) = p)
    (y : M ⊗[Q] P) :
    TensorProduct.map .id q (TensorProduct.map .id i y) = y := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul m p => simp only [TensorProduct.map_tmul, LinearMap.id_apply, h]

/-- If a linear map $g\colon P\to F$ of graded modules preserves degrees, then so does
$\operatorname{id}_M\otimes g\colon M\otimes_QP\to M\otimes_QF$. -/
theorem map_id_mem_tensorGrade (ℳ : ℕ → Submodule Q M) {𝒢 : ℕ → Submodule Q P}
    {ℱ : ℕ → Submodule Q F} {g : P →ₗ[Q] F} (hg : ∀ n, ∀ p ∈ 𝒢 n, g p ∈ ℱ n) (n : ℕ)
    (y : M ⊗[Q] P) (hy : y ∈ tensorGrade ℳ 𝒢 n) :
    TensorProduct.map .id g y ∈ tensorGrade ℳ ℱ n :=
  map_mem_tensorGrade (f := .id) (fun _ _ h ↦ h) hg hy

/-- If a linear map $g\colon P\to F$ commutes with the differentials of `P` and `F`, then
$\operatorname{id}_M\otimes g$ commutes with the differentials of $M\otimes_QP$ and
$M\otimes_QF$. -/
theorem map_id_tensorDifferential (ℳ : ℕ → Submodule Q M) [Decomposition ℳ] (dM : M →ₗ[Q] M)
    {dP : P →ₗ[Q] P} {dF : F →ₗ[Q] F} {g : P →ₗ[Q] F} (hdg : ∀ p, g (dP p) = dF (g p))
    (y : M ⊗[Q] P) : TensorProduct.map .id g (tensorDifferential ℳ dM dP y) =
      tensorDifferential ℳ dM dF (TensorProduct.map .id g y) :=
  map_tensorDifferential (𝒩 := ℳ) (dM := dM) (dN := dM) (f := .id) (fun _ _ h ↦ h) (fun _ ↦ rfl)
    hdg y

private theorem rTensor_map_id (θ : M →ₗ[Q] N) (g : P →ₗ[Q] F) (y : M ⊗[Q] P) :
    θ.rTensor F (TensorProduct.map .id g y) = TensorProduct.map .id g (θ.rTensor P y) := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul m p => simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.id_apply]

/-- **Tensor products with complexes of projective modules preserve quasi-isomorphisms.**  Let $P$
be a complex of projective $Q$-modules, zero in negative degrees, and let $\theta : M \to N$ be a
quasi-isomorphism.  Then $\theta \otimes_Q P$ is a quasi-isomorphism.  For free modules this is
[Avr98, Proposition 1.3.2]. -/
theorem IsGradeQuasiIso.rTensor (hℳ : IsGradedComplex ℳ dM) (h𝒩 : IsGradedComplex 𝒩 dN)
    {𝒢 : ℕ → Submodule Q P} [Decomposition 𝒢] {dP : P →ₗ[Q] P} (h𝒢 : IsGradedComplex 𝒢 dP)
    (hP : ∀ n, Module.Projective Q (𝒢 n)) {θ : M →ₗ[Q] N} (hθ : IsGradeQuasiIso ℳ dM 𝒩 dN θ) :
    IsGradeQuasiIso (tensorGrade ℳ 𝒢) (tensorDifferential ℳ dM dP) (tensorGrade 𝒩 𝒢)
      (tensorDifferential 𝒩 dN dP) (θ.rTensor P) := by
  obtain ⟨Λ, deg, dF, i, q, hF, hi, hq, hdi, hdq, hqi⟩ := exists_retract_basisGrade h𝒢 hP
  exact (hθ.rTensor_basisGrade deg hℳ h𝒩 hF).of_retract
    (i := TensorProduct.map .id i) (q := TensorProduct.map .id q)
    (j := TensorProduct.map .id i) (p := TensorProduct.map .id q)
    (map_id_mem_tensorGrade ℳ hi) (map_id_mem_tensorGrade ℳ hq)
    (map_id_mem_tensorGrade 𝒩 hi) (map_id_mem_tensorGrade 𝒩 hq)
    (map_id_tensorDifferential ℳ dM hdi) (map_id_tensorDifferential ℳ dM hdq)
    (map_id_tensorDifferential 𝒩 dN hdi) (map_id_tensorDifferential 𝒩 dN hdq)
    (map_id_map_id hqi) (map_id_map_id hqi) (rTensor_map_id θ i) (rTensor_map_id θ q)

end Projective

end DifferentialGraded
