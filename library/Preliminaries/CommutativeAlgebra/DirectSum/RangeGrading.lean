/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DirectSum/RangeGrading.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition

/-!
# The grading of a direct sum by its summands

## Main definitions

* `DirectSum.rangeGrading`: the image of `V i` in `⨁ i, V i`.
* `DirectSum.rangeGradingDecomposition`: the decomposition by these submodules.
* `DirectSum.rangeGradingEquiv`: the isomorphism of the `i`-th submodule with `V i`.
-/

@[expose] public section

namespace DirectSum

universe u

variable (R : Type u) [Semiring R] {ι : Type*} (V : ι → Type*) [DecidableEq ι]
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]

/-- The `i`-th summand of `⨁ i, V i`, as a submodule. -/
abbrev rangeGrading (i : ι) : Submodule R (DirectSum ι V) :=
  LinearMap.range (DirectSum.lof R ι V i)

/-- An element lies in the `i`-th summand if and only if it is the image of an element of `V i`. -/
theorem mem_rangeGrading (i : ι) (z : DirectSum ι V) :
    z ∈ rangeGrading R V i ↔ ∃ a : V i, z = DirectSum.of V i a := by
  simp only [LinearMap.mem_range, DirectSum.lof_eq_of, eq_comm]

/-- The decomposition of `⨁ i, V i` by its summands. -/
@[instance_reducible]
noncomputable def rangeGradingDecomposition : DirectSum.Decomposition (rangeGrading R V) :=
  DirectSum.Decomposition.ofLinearMap _
    (DirectSum.toModule R ι _ fun i ↦
      (DirectSum.lof R ι (fun i ↦ rangeGrading R V i) i).comp
        (DirectSum.lof R ι V i).rangeRestrict)
    (by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, DirectSum.toModule_lof,
        LinearMap.id_apply]
      rfl)
    (by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      rintro ⟨x, y, rfl⟩
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, DirectSum.toModule_lof,
        LinearMap.id_apply]
      rfl)

/-- The map from `V i` to the `i`-th summand is bijective. -/
theorem rangeRestrict_lof_bijective (i : ι) :
    Function.Bijective (DirectSum.lof R ι V i).rangeRestrict := by
  refine ⟨(LinearMap.injective_rangeRestrict_iff _).2 fun a b hab ↦ ?_,
    LinearMap.surjective_rangeRestrict _⟩
  exact DirectSum.of_injective (β := V) i (by simpa only [DirectSum.lof_eq_of] using hab)

/-- The isomorphism of the `i`-th summand with `V i`. -/
noncomputable def rangeGradingEquiv (i : ι) : rangeGrading R V i ≃ₗ[R] V i :=
  (LinearEquiv.ofBijective _ (rangeRestrict_lof_bijective R V i)).symm

/-- `rangeGradingEquiv` sends `DirectSum.of V i x` to `x`. -/
theorem rangeGradingEquiv_apply_of (i : ι) (x : V i) :
    rangeGradingEquiv R V i ⟨DirectSum.of V i x, ⟨x, DirectSum.lof_eq_of R ι V i x⟩⟩ = x :=
  (LinearEquiv.ofBijective _ (rangeRestrict_lof_bijective R V i)).symm_apply_eq.2
    (Subtype.ext (DirectSum.lof_eq_of R ι V i x).symm)

/-- If an element of the `i`-th summand is `DirectSum.of V i w`, then `rangeGradingEquiv` sends it
to `w`. -/
theorem rangeGradingEquiv_eq_of_coe_eq {i : ι} (z : rangeGrading R V i) (w : V i)
    (hz : (z : DirectSum ι V) = DirectSum.of V i w) : rangeGradingEquiv R V i z = w := by
  have hw : DirectSum.of V i w ∈ rangeGrading R V i := ⟨w, DirectSum.lof_eq_of R ι V i w⟩
  rw [show z = (⟨DirectSum.of V i w, hw⟩ : rangeGrading R V i) from Subtype.ext hz]
  exact rangeGradingEquiv_apply_of R V i w

variable {R V}

/-- Heterogeneously equal elements have the same image in the direct sum. -/
theorem of_eq_of_heq {i j : ι} {a : V i} {b : V j} (e : i = j) (h : HEq a b) :
    DirectSum.of V i a = DirectSum.of V j b := by
  subst j
  cases h
  rfl

end DirectSum

namespace DirectSum

universe u

variable {R : Type u} [Semiring R] {ι : Type*} {V : ι → Type*} [DecidableEq ι]
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

/-- The map `DirectSum.of V i` commutes with `a - r • b`. -/
theorem of_sub_smul (i : ι) (a b : V i) (r : R) :
    DirectSum.of V i (a - r • b) = DirectSum.of V i a - r • DirectSum.of V i b := by
  simp only [← DirectSum.lof_eq_of R, map_sub, map_smul]

end DirectSum
