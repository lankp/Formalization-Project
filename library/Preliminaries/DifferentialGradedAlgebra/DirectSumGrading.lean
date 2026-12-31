/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the grading of a direct sum of
graded modules, in a module of its own.
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition

/-!
# The grading of a direct sum of graded modules

For a family of graded modules `X i = ⨁ₙ g i n`, the direct sum `⨁ᵢ X i` is graded by the submodules
of the elements all of whose components are homogeneous of the same degree. -/

@[expose] public section

open scoped DirectSum

namespace DirectSum

section

variable {R ι κ : Type*} [Semiring R] {X : ι → Type*} [∀ i, AddCommMonoid (X i)]
  [∀ i, Module R (X i)]

/-- The elements of `⨁ᵢ X i` all of whose components are homogeneous of degree `n`. -/
def componentwiseGrading (g : ∀ i, κ → Submodule R (X i)) (n : κ) : Submodule R (⨁ i, X i) where
  carrier := {x | ∀ i, x i ∈ g i n}
  add_mem' hx hy i := (g i n).add_mem (hx i) (hy i)
  zero_mem' i := (g i n).zero_mem
  smul_mem' r _ hx i := (g i n).smul_mem r (hx i)

/-- Homogeneity in a direct sum is componentwise. -/
theorem mem_componentwiseGrading {g : ∀ i, κ → Submodule R (X i)} {n : κ} {x : ⨁ i, X i} :
    x ∈ componentwiseGrading g n ↔ ∀ i, x i ∈ g i n := Iff.rfl

/-- The coprojections of a direct sum preserve homogeneity. -/
theorem lof_mem_componentwiseGrading [DecidableEq ι] {g : ∀ i, κ → Submodule R (X i)} {n : κ}
    (j : ι) {y : X j} (hy : y ∈ g j n) : lof R ι X j y ∈ componentwiseGrading g n := by
  intro i
  rw [lof_eq_of]
  by_cases h : i = j
  · subst h
    simpa only [of_eq_same] using hy
  · simpa only [of_eq_of_ne _ _ _ h] using (g i n).zero_mem

end

section

variable {R ι κ : Type*} [DecidableEq κ] [Ring R] {X : ι → Type*} [∀ i, AddCommGroup (X i)]
  [∀ i, Module R (X i)] (g : ∀ i, κ → Submodule R (X i)) [∀ i, Decomposition (g i)]

/-- The homogeneous parts of a direct sum of graded modules are independent. -/
theorem iSupIndep_componentwiseGrading : iSupIndep (componentwiseGrading g) := by
  refine iSupIndep_def.mpr fun n ↦ Submodule.disjoint_def.mpr fun x hx hx' ↦ DirectSum.ext fun j ↦
    ?_
  have hle (m : κ) : (componentwiseGrading g m).map (component R ι X j) ≤ g j m := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx j
  have hj : x j ∈ ⨆ m, ⨆ (_ : m ≠ n), g j m := by
    have h : component R ι X j x ∈ (⨆ m, ⨆ (_ : m ≠ n), componentwiseGrading g m).map
        (component R ι X j) := ⟨x, hx', rfl⟩
    simp only [Submodule.map_iSup] at h
    exact iSup₂_mono (fun m _ ↦ hle m) h
  exact Submodule.disjoint_def.mp
    (iSupIndep_def.mp (Decomposition.isInternal (g j)).submodule_iSupIndep n) _ (hx j) hj

/-- The homogeneous parts of a direct sum of graded modules span it. -/
theorem iSup_componentwiseGrading : ⨆ n, componentwiseGrading g n = ⊤ := by
  classical
  refine eq_top_iff.mpr fun x _ ↦ ?_
  rw [← sum_support_of x]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hj : (⨆ n, g j n).map (lof R ι X j) ≤ ⨆ n, componentwiseGrading g n := by
    rw [Submodule.map_iSup]
    refine iSup_mono fun n ↦ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact lof_mem_componentwiseGrading j hy
  exact hj ⟨x j, by simp [(Decomposition.isInternal (g j)).submodule_iSup_eq_top], rfl⟩

/-- A direct sum of graded modules is graded by its componentwise homogeneous elements. -/
@[instance_reducible]
noncomputable def componentwiseDecomposition : Decomposition (componentwiseGrading g) :=
  (isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_componentwiseGrading g)
    (iSup_componentwiseGrading g)).chooseDecomposition _

end

/-- The grading `n ↦ ℳ (e n)` that arises from a grading `ℳ` by a bijection `e` of the degrees. -/
@[instance_reducible]
noncomputable def Decomposition.reindex {R M κ κ' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DecidableEq κ] [DecidableEq κ'] (ℳ : κ → Submodule R M) [Decomposition ℳ] (e : κ' ≃ κ) :
    Decomposition fun n ↦ ℳ (e n) :=
  have h := (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top ℳ).mp (Decomposition.isInternal ℳ)
  (isInternal_submodule_of_iSupIndep_of_iSup_eq_top (h.1.comp e.injective)
    ((e.iSup_comp (g := ℳ)).trans h.2)).chooseDecomposition _

end DirectSum
