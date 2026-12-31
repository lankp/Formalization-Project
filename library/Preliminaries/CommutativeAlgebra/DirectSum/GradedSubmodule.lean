/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DirectSum/GradedSubmodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Gradings of submodules and quotients

## Main definitions

* `Submodule.inducedGrading`: the grading `(ℳ i).comap p.subtype` of a submodule `p`.
* `Submodule.quotientGrading`: the grading `(ℳ i).map p.mkQ` of the quotient `M ⧸ p`.
* `Submodule.inducedGrading.decomposition`, `Submodule.quotientGrading.decomposition`: their
  decompositions, for a homogeneous submodule.
* `Submodule.inducedGrading.decompositionOfEqISup`: the decomposition of the supremum of an
  independent family.

## Main results

* `DirectSum.coe_decompose_apply_map`: a linear map that preserves gradings commutes with taking
  components.
* `DirectSum.isHomogeneous_range`, `DirectSum.isHomogeneous_ker`: the range and the kernel of a map
  that shifts degrees are homogeneous.
-/

@[expose] public section

universe u v w

namespace DirectSum

variable {R : Type u} [Ring R] {ι : Type v} [DecidableEq ι]

section Map

variable {ι' : Type*} [DecidableEq ι'] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (ℳ : ι → Submodule R M) (𝒩 : ι' → Submodule R N) [Decomposition ℳ] [Decomposition 𝒩]
  (f : M →ₗ[R] N) {σ : ι → ι'} (hf : ∀ i, ∀ x ∈ ℳ i, f x ∈ 𝒩 (σ i))

include hf

/-- If a linear map sends the part of degree `i` to that of degree `σ i`, with `σ` injective, then
the component of degree `σ i` of `f x` is the image of the component of degree `i` of `x`. -/
theorem coe_decompose_apply_map_of_injective (hσ : Function.Injective σ) (x : M) (i : ι) :
    (decompose 𝒩 (f x) (σ i) : N) = f (decompose ℳ x i) := by
  induction x using Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous j m =>
    obtain rfl | hij := eq_or_ne j i
    · rw [decompose_of_mem_same 𝒩 (hf j m m.2), decompose_of_mem_same ℳ m.2]
    · rw [decompose_of_mem_ne 𝒩 (hf j m m.2) (hσ.ne hij), decompose_of_mem_ne ℳ m.2 hij, map_zero]
  | add x y hx hy => simp [hx, hy]

/-- The range of a linear map that sends homogeneous elements to homogeneous ones is
homogeneous. -/
theorem isHomogeneous_range : SetLike.IsHomogeneous 𝒩 (LinearMap.range f) := by
  rintro i _ ⟨x, rfl⟩
  induction x using Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous j m =>
    obtain rfl | hij := eq_or_ne (σ j) i
    · rw [decompose_of_mem_same 𝒩 (hf j m m.2)]
      exact ⟨m, rfl⟩
    · rw [decompose_of_mem_ne 𝒩 (hf j m m.2) hij]
      exact Submodule.zero_mem _
  | add x y hx hy => simpa using Submodule.add_mem _ hx hy

/-- The kernel of a linear map that shifts degrees along an injection is homogeneous. -/
theorem isHomogeneous_ker (hσ : Function.Injective σ) :
    SetLike.IsHomogeneous ℳ (LinearMap.ker f) := fun i x hx ↦ by
  rw [LinearMap.mem_ker, ← coe_decompose_apply_map_of_injective ℳ 𝒩 f hf hσ,
    LinearMap.mem_ker.mp hx]
  simp

/-- The part of degree `σ i` of the range of `f` is the image of the part of degree `i`. -/
theorem range_inf_eq_map (hσ : Function.Injective σ) (i : ι) :
    LinearMap.range f ⊓ 𝒩 (σ i) = (ℳ i).map f := by
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mpr fun x hx ↦ ⟨⟨x, rfl⟩, hf i x hx⟩)
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  exact ⟨_, (decompose ℳ x i).2, by
    rw [← coe_decompose_apply_map_of_injective ℳ 𝒩 f hf hσ, decompose_of_mem_same 𝒩 hx]⟩

end Map

/-- A linear map that preserves gradings commutes with taking components. -/
theorem coe_decompose_apply_map {M N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (ℳ : ι → Submodule R M) (𝒩 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] (f : M →ₗ[R] N)
    (hf : ∀ (i : ι) (x : M), x ∈ ℳ i → f x ∈ 𝒩 i) (x : M) (i : ι) :
    (DirectSum.decompose 𝒩 (f x) i : N) = f ((DirectSum.decompose ℳ x i : M)) :=
  coe_decompose_apply_map_of_injective ℳ 𝒩 f hf Function.injective_id x i

/-- The degree-`i` component of an element of `⨆_{j ≠ i} ℳ j` vanishes. -/
theorem coe_decompose_apply_eq_zero_of_mem_iSup_ne {M : Type w} [AddCommGroup M] [Module R M]
    (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ] (i : ι) (z : M)
    (hz : z ∈ ⨆ (j : ι) (_ : j ≠ i), ℳ j) :
    (DirectSum.decompose ℳ z i : M) = 0 := by
  classical
  induction hz using Submodule.iSup_induction' with
  | mem j z hzj =>
      by_cases hj : j = i
      · subst hj
        rw [iSup_neg (fun h ↦ h rfl), Submodule.mem_bot] at hzj
        simp [hzj]
      · rw [iSup_pos hj] at hzj
        simp [DirectSum.decompose_of_mem ℳ hzj, DirectSum.of_apply, hj]
  | zero => simp
  | add a b _ _ iha ihb =>
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, iha, ihb, add_zero]

end DirectSum

namespace Submodule

variable {R : Type u} [Ring R] {ι : Type v} {M : Type w} [AddCommGroup M] [Module R M]

section Map

variable {N : Type*} [AddCommGroup N] [Module R N] {ℳ : ι → Submodule R M}

/-- The preimages of an independent family under an injective linear map are independent. -/
theorem iSupIndep_comap_of_injective (φ : N →ₗ[R] M) (hφ : Function.Injective φ)
    (h : iSupIndep ℳ) : iSupIndep fun i ↦ (ℳ i).comap φ := by
  refine fun i ↦ Submodule.disjoint_def.mpr fun x hx hx' ↦ hφ ?_
  rw [map_zero]
  exact Submodule.disjoint_def.mp (h i) (φ x) hx
    (iSup₂_le (fun j hj ↦ comap_mono (le_iSup₂ (f := fun j (_ : j ≠ i) ↦ ℳ j) j hj)) hx')

/-- If the range of an injective linear map is homogeneous, then its source is spanned by the
preimages of the parts of the target. -/
theorem iSup_comap_eq_top_of_isHomogeneous_range [DecidableEq ι] [DirectSum.Decomposition ℳ]
    (φ : N →ₗ[R] M) (hφ : Function.Injective φ)
    (h : DirectSum.SetLike.IsHomogeneous ℳ (LinearMap.range φ)) : ⨆ i, (ℳ i).comap φ = ⊤ := by
  classical
  refine map_injective_of_injective hφ (le_antisymm (map_mono le_top) ?_)
  rw [map_iSup, map_top]
  intro x hx
  rw [← DirectSum.sum_support_decompose ℳ x]
  refine sum_mem fun i _ ↦ mem_iSup_of_mem i ?_
  rw [map_comap_eq]
  exact ⟨h i hx, (DirectSum.decompose ℳ x i).2⟩

/-- The images of the parts of a graded module under a linear map with homogeneous kernel are
independent. -/
theorem iSupIndep_map_of_isHomogeneous_ker [DecidableEq ι] [DirectSum.Decomposition ℳ]
    (φ : M →ₗ[R] N) (h : DirectSum.SetLike.IsHomogeneous ℳ (LinearMap.ker φ)) :
    iSupIndep fun i ↦ (ℳ i).map φ := by
  refine fun i ↦ Submodule.disjoint_def.mpr ?_
  rintro _ ⟨y, hy, rfl⟩ hy'
  simp only [← map_iSup] at hy'
  obtain ⟨z, hz, hzy⟩ := hy'
  have := h i (show y - z ∈ LinearMap.ker φ by rw [LinearMap.mem_ker, map_sub, hzy, sub_self])
  rwa [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
    DirectSum.decompose_of_mem_same ℳ hy,
    DirectSum.coe_decompose_apply_eq_zero_of_mem_iSup_ne ℳ i z hz,
    sub_zero] at this

end Map

/-- The grading of a submodule `p` by the submodules `ℳ i ⊓ p`. -/
def inducedGrading (ℳ : ι → Submodule R M) (p : Submodule R M) (i : ι) : Submodule R p :=
  (ℳ i).comap p.subtype

/-- An element of `p` lies in `inducedGrading ℳ p i` if and only if it lies in `ℳ i`. -/
theorem mem_inducedGrading {ℳ : ι → Submodule R M} {p : Submodule R M} {i : ι} {x : p} :
    x ∈ inducedGrading ℳ p i ↔ (x : M) ∈ ℳ i := Iff.rfl

/-- The image of `inducedGrading ℳ p i` in `M` is `ℳ i ⊓ p`. -/
theorem map_subtype_inducedGrading (ℳ : ι → Submodule R M) (p : Submodule R M) (i : ι) :
    Submodule.map p.subtype (inducedGrading ℳ p i) = ℳ i ⊓ p := by
  rw [inducedGrading, Submodule.map_comap_subtype, inf_comm]

/-- The grading of a submodule induced by an independent family is independent. -/
theorem inducedGrading_iSupIndep {ℳ : ι → Submodule R M} (h : iSupIndep ℳ)
    (p : Submodule R M) : iSupIndep (inducedGrading ℳ p) :=
  iSupIndep_comap_of_injective p.subtype p.injective_subtype h

/-- A homogeneous submodule is spanned by its induced grading. -/
theorem inducedGrading_iSup_eq_top [DecidableEq ι] {ℳ : ι → Submodule R M}
    [DirectSum.Decomposition ℳ]
    {p : Submodule R M} (hp : ∀ (i : ι) (m : M), m ∈ p → (DirectSum.decompose ℳ m i : M) ∈ p) :
    iSup (inducedGrading ℳ p) = ⊤ :=
  iSup_comap_eq_top_of_isHomogeneous_range p.subtype p.injective_subtype
    (by rwa [p.range_subtype])

/-- The supremum of a family is spanned by the induced grading. -/
theorem inducedGrading_iSup_eq_top_of_eq_iSup (ℳ : ι → Submodule R M) {p : Submodule R M}
    (hp : p = ⨆ i, ℳ i) : iSup (inducedGrading ℳ p) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨y, hy⟩ -
  have hy' : y ∈ ⨆ i, ℳ i := hp ▸ hy
  induction hy' using Submodule.iSup_induction' with
  | mem i z hz => exact Submodule.mem_iSup_of_mem i hz
  | zero => exact Submodule.zero_mem _
  | add a b ha hb iha ihb => exact Submodule.add_mem _ (iha (hp ▸ ha)) (ihb (hp ▸ hb))

/-- The decomposition of a homogeneous submodule. -/
@[instance_reducible]
noncomputable def inducedGrading.decomposition [DecidableEq ι] (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (p : Submodule R M)
    (hp : ∀ (i : ι) (m : M), m ∈ p → (DirectSum.decompose ℳ m i : M) ∈ p) :
    DirectSum.Decomposition (inducedGrading ℳ p) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (inducedGrading_iSupIndep
      (DirectSum.Decomposition.isInternal ℳ).submodule_iSupIndep p)
    (inducedGrading_iSup_eq_top hp)).chooseDecomposition _

/-- The decomposition of the supremum of an independent family. -/
@[instance_reducible]
noncomputable def inducedGrading.decompositionOfEqISup [DecidableEq ι] (ℳ : ι → Submodule R M)
    (h : iSupIndep ℳ) (p : Submodule R M) (hp : p = ⨆ i, ℳ i) :
    DirectSum.Decomposition (inducedGrading ℳ p) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (inducedGrading_iSupIndep h p)
    (inducedGrading_iSup_eq_top_of_eq_iSup ℳ hp)).chooseDecomposition _

/-- The grading of `M ⧸ p` by the images of the `ℳ i`. -/
def quotientGrading (ℳ : ι → Submodule R M) (p : Submodule R M) (i : ι) :
    Submodule R (M ⧸ p) :=
  (ℳ i).map p.mkQ

/-- The grading of the quotient by a homogeneous submodule is independent. -/
theorem quotientGrading_iSupIndep [DecidableEq ι] {ℳ : ι → Submodule R M}
    [DirectSum.Decomposition ℳ]
    {p : Submodule R M}
    (hp : ∀ (i : ι) (m : M), m ∈ p → (DirectSum.decompose ℳ m i : M) ∈ p) :
    iSupIndep (quotientGrading ℳ p) :=
  iSupIndep_map_of_isHomogeneous_ker p.mkQ (by rwa [p.ker_mkQ])

/-- The grading of a quotient of a graded module spans the quotient. -/
theorem quotientGrading_iSup_eq_top [DecidableEq ι] (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ]
    (p : Submodule R M) : iSup (quotientGrading ℳ p) = ⊤ := by
  rw [eq_top_iff]
  rintro ybar -
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective p ybar
  have hy : y ∈ iSup ℳ :=
    (DirectSum.Decomposition.isInternal ℳ).submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hy using Submodule.iSup_induction' with
  | mem j z hz => exact Submodule.mem_iSup_of_mem j ⟨z, hz, rfl⟩
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb

/-- The decomposition of the quotient by a homogeneous submodule. -/
@[instance_reducible]
noncomputable def quotientGrading.decomposition [DecidableEq ι] (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (p : Submodule R M)
    (hp : ∀ (i : ι) (m : M), m ∈ p → (DirectSum.decompose ℳ m i : M) ∈ p) :
    DirectSum.Decomposition (quotientGrading ℳ p) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (quotientGrading_iSupIndep hp) (quotientGrading_iSup_eq_top ℳ p)).chooseDecomposition _

end Submodule
