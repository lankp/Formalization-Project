/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DirectSum/HomogeneousSubquotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Gradings of a homogeneous submodule and of its quotient by additive subgroups

## Main definitions

* `DCAG.GradedModule.subGrade`, `DCAG.GradedModule.quotGrade`: the parts of degree `i` of a
  submodule `p` and of `M ⧸ p`.
* `DCAG.GradedModule.subGradeDecomposition`, `DCAG.GradedModule.quotGradeDecomposition`: their
  decompositions, for `p` homogeneous.

## Main results

* `DCAG.GradedModule.subGrade_gradedSMul`, `DCAG.GradedModule.quotGrade_gradedSMul`: both gradings
  are compatible with the action of a graded ring.
-/

@[expose] public noncomputable section

open DirectSum

namespace DCAG.GradedModule

universe uι uS uM

variable {ι : Type uι} [DecidableEq ι]
variable {S : Type uS} {M : Type uM} [CommRing S] [AddCommGroup M] [Module S M]
variable (ℳ : ι → AddSubgroup M) [Decomposition ℳ] (p : Submodule S M)

/-! ### Degreewise behaviour of a grading-preserving map -/

/-- The component of degree `i` of a sum of homogeneous elements `m j ∈ 𝒩 j` over `s` is `m i` if
`i ∈ s` and `0` otherwise. -/
private theorem decompose_sum_apply {N : Type*} [AddCommGroup N] (𝒩 : ι → AddSubgroup N)
    [Decomposition 𝒩] (s : Finset ι) (m : ι → N) (hm : ∀ j, m j ∈ 𝒩 j) (i : ι) :
    (DirectSum.decompose 𝒩 (∑ j ∈ s, m j) i : N) = if i ∈ s then m i else 0 := by
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  split_ifs with hi
  · rw [Finset.sum_eq_single_of_mem i hi fun j _ hji ↦
      DirectSum.decompose_of_mem_ne 𝒩 (hm j) hji]
    exact DirectSum.decompose_of_mem_same 𝒩 (hm i)
  · exact Finset.sum_eq_zero fun j hj ↦
      DirectSum.decompose_of_mem_ne 𝒩 (hm j) (by rintro rfl; exact hi hj)

/-- An additive map that preserves gradings commutes with taking components. -/
theorem decompose_apply_map {N : Type*} [AddCommGroup N] (𝒩 : ι → AddSubgroup N)
    [Decomposition 𝒩] (f : M →+ N) (hf : ∀ (i : ι) (m : M), m ∈ ℳ i → f m ∈ 𝒩 i) (x : M)
    (i : ι) :
    ((DirectSum.decompose 𝒩 (f x) i : N)) = f ((DirectSum.decompose ℳ x i : M)) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose ℳ x]
  rw [map_sum, decompose_sum_apply 𝒩 _ _ (fun j ↦ hf j _ (DirectSum.decompose ℳ x j).2)]
  split_ifs with hi
  · rfl
  · rw [DFinsupp.notMem_support_iff.1 hi]
    simp

/-! ### The grading of a homogeneous submodule -/

/-- The part of degree `i` of a submodule `p` of a graded module. -/
def subGrade (i : ι) : AddSubgroup p := (ℳ i).comap p.subtype.toAddMonoidHom

/-- The inclusion of the part of degree `i` of `p` into that of `M`. -/
def subGradeIncl (i : ι) : subGrade ℳ p i →+ ℳ i where
  toFun x := ⟨((x : p) : M), x.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [DecidableEq ι] [Decomposition ℳ] in
/-- The inclusion `subGradeIncl` on elements. -/
@[simp] theorem subGradeIncl_coe {i : ι} (x : subGrade ℳ p i) :
    ((subGradeIncl ℳ p i x : M)) = ((x : p) : M) := rfl

omit [DecidableEq ι] [Decomposition ℳ] in
/-- The inclusion `subGradeIncl` is injective. -/
theorem subGradeIncl_injective (i : ι) :
    Function.Injective (subGradeIncl ℳ p i) :=
  fun _ _ h ↦ Subtype.ext <| Subtype.ext (congrArg Subtype.val h :)

omit [Decomposition ℳ] in
/-- The sum of components of `p` is their sum in `M`. -/
theorem subtype_comp_coeAddMonoidHom_subGrade :
    p.subtype.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom (subGrade ℳ p)) =
      (DirectSum.coeAddMonoidHom ℳ).comp (DirectSum.map (subGradeIncl ℳ p)) :=
  DirectSum.addHom_ext fun _ _ ↦ by simp

/-- A homogeneous submodule is the direct sum of its parts. -/
theorem isInternal_subGrade (hp : SetLike.IsHomogeneous ℳ p) :
    DirectSum.IsInternal (subGrade ℳ p) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    have h : DirectSum.map (subGradeIncl ℳ p) z = 0 := (Decomposition.isInternal ℳ).1 <| by
      simpa [hz] using (DFunLike.congr_fun (subtype_comp_coeAddMonoidHom_subGrade ℳ p) z).symm
    exact DirectSum.ext fun i ↦ subGradeIncl_injective ℳ p i (by simpa using congrArg (· i) h)
  · intro x
    refine ⟨∑ i ∈ (DirectSum.decompose ℳ (x : M)).support,
      DirectSum.of (fun i ↦ subGrade ℳ p i) i
        ⟨⟨((DirectSum.decompose ℳ (x : M) i : M)), hp i x.2⟩,
          (DirectSum.decompose ℳ (x : M) i).2⟩, Subtype.ext ?_⟩
    simpa using DirectSum.sum_support_decompose ℳ (x : M)

/-- The decomposition of a homogeneous submodule. -/
@[instance_reducible]
def subGradeDecomposition (hp : SetLike.IsHomogeneous ℳ p) :
    Decomposition (subGrade ℳ p) :=
  (isInternal_subGrade ℳ p hp).chooseDecomposition

section GradedSMul

variable {ιA : Type*} {σA : Type*} [AddMonoid ιA] [SetLike σA S] [AddSubmonoidClass σA S]
  (𝒮 : ιA → σA) [VAdd ιA ι] [SetLike.GradedSMul 𝒮 ℳ]

omit [DecidableEq ι] [Decomposition ℳ] [AddMonoid ιA] [AddSubmonoidClass σA S] in
/-- The grading of a submodule is compatible with the action of a graded ring. -/
theorem subGrade_gradedSMul : SetLike.GradedSMul 𝒮 (subGrade ℳ p) where
  smul_mem _ _ _ _ ha hx := SetLike.GradedSMul.smul_mem (A := 𝒮) (B := ℳ) ha hx

end GradedSMul

/-! ### The grading of the quotient by a homogeneous submodule -/

/-- The part of degree `i` of `M ⧸ p`: the image of that of `M`. -/
def quotGrade (i : ι) : AddSubgroup (M ⧸ p) := (ℳ i).map p.mkQ.toAddMonoidHom

omit [DecidableEq ι] [Decomposition ℳ] in
/-- An element of `M ⧸ p` has degree `i` if and only if it is the class of an element of `ℳ i`. -/
theorem mem_quotGrade {i : ι} {y : M ⧸ p} :
    y ∈ quotGrade ℳ p i ↔ ∃ m ∈ ℳ i, p.mkQ m = y := by
  simp [quotGrade]

omit [DecidableEq ι] [Decomposition ℳ] in
/-- The class of an element of `ℳ i` has degree `i`. -/
theorem mkQ_mem_quotGrade {i : ι} {m : M} (hm : m ∈ ℳ i) :
    p.mkQ m ∈ quotGrade ℳ p i := ⟨m, hm, rfl⟩

/-- The quotient by a homogeneous submodule is the direct sum of its parts. -/
theorem isInternal_quotGrade (hp : SetLike.IsHomogeneous ℳ p) :
    DirectSum.IsInternal (quotGrade ℳ p) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    choose m hm hmeq using fun i ↦ (mem_quotGrade ℳ p).1 (z i).2
    have hmem : (∑ i ∈ z.support, m i) ∈ p := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum, ← hz,
        DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
      exact Finset.sum_congr rfl fun i _ ↦ hmeq i
    refine DirectSum.ext fun i ↦ ?_
    by_cases hi : i ∈ z.support
    · have hdec : (DirectSum.decompose ℳ (∑ j ∈ z.support, m j) i : M) = m i := by
        simpa [hi] using decompose_sum_apply ℳ z.support m hm i
      have := hp i hmem
      rw [hdec, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, hmeq] at this
      exact Subtype.ext (by simpa using this)
    · simpa using DFinsupp.notMem_support_iff.1 hi
  · intro y
    obtain ⟨x, rfl⟩ := p.mkQ_surjective y
    refine ⟨∑ i ∈ (DirectSum.decompose ℳ x).support,
      DirectSum.of (fun i ↦ quotGrade ℳ p i) i
        ⟨p.mkQ ((DirectSum.decompose ℳ x i : M)),
          mkQ_mem_quotGrade ℳ p (DirectSum.decompose ℳ x i).2⟩, ?_⟩
    simp only [map_sum, DirectSum.coeAddMonoidHom_of]
    rw [← map_sum, DirectSum.sum_support_decompose ℳ x]

/-- The decomposition of the quotient by a homogeneous submodule. -/
@[instance_reducible]
def quotGradeDecomposition (hp : SetLike.IsHomogeneous ℳ p) :
    Decomposition (quotGrade ℳ p) :=
  (isInternal_quotGrade ℳ p hp).chooseDecomposition

section GradedSMulQuot

variable {ιA : Type*} {σA : Type*} [AddMonoid ιA] [SetLike σA S] [AddSubmonoidClass σA S]
  (𝒮 : ιA → σA) [VAdd ιA ι] [SetLike.GradedSMul 𝒮 ℳ]

omit [DecidableEq ι] [Decomposition ℳ] [AddMonoid ιA] [AddSubmonoidClass σA S] in
/-- The grading of a quotient is compatible with the action of a graded ring. -/
theorem quotGrade_gradedSMul : SetLike.GradedSMul 𝒮 (quotGrade ℳ p) where
  smul_mem {i j a y} ha hy := by
    obtain ⟨n, hn, rfl⟩ := (mem_quotGrade ℳ p).1 hy
    exact mkQ_mem_quotGrade ℳ p (SetLike.GradedSMul.smul_mem (A := 𝒮) (B := ℳ) ha hn)

end GradedSMulQuot

end DCAG.GradedModule
