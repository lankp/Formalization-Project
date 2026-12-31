/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableLowDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.ChainColimit
public import Preliminaries.DividedPowerAlgebra.TateResolution.ComponentSubring
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Basic

/-!
# The low degrees of a set-variable extension and of the colimit of a sequence

An extension by variables of degree $d$ does not change the degrees below $d$. If the step
$B_n \to B_{n + 1}$ of a sequence adjoins variables of degree $n + 1$, then the part of degree $m$
of its colimit is the image of the part of degree $m$ of $B_m$.

## Main results

* `DividedPowers.TateResolution.IsSetVariableExtension.exists_coefficient_of_mem_grade_lt`: the
  statement for one extension.
* `DividedPowers.TateResolution.exists_chainColimitInclusion_eq_of_mem_grade`: the statement for
  the colimit.

## References

* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w z

section OneStep

variable {R : Type u} {A : Type v} {C : Type z} {J : Type w}
  [CommRing R] [Ring A] [Algebra R A] [Ring C] [Algebra R C]
  (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
  (γ : DividedPowerStructure Aᵢ)
  (Cᵢ : ℕ → Submodule R C) [GradedAlgebra Cᵢ] [IsStrictlyGradedComm Cᵢ]
  (δ : DividedPowerStructure Cᵢ)
  (ι : A →ₐ[R] C) (T : J → C) (d : ℕ) (hd : 0 < d)

private theorem dpow_generator_mem_of_isSetVariableExtension
    (hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι T d hd) (j : J) (n : ℕ) :
    ∃ m, δ.dpow n (T j) ∈ Cᵢ m ∧ (m < d → δ.dpow n (T j) ∈ ι.range) := by
  by_cases hpos : T j ∈ positiveEvenPart Cᵢ
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [δ.dpow_zero hpos]
      exact ⟨0, SetLike.one_mem_graded Cᵢ, fun _ ↦ ι.range.one_mem⟩
    · rcases positiveEven_homogeneous_eq_zero_or_grade Cᵢ (hC.generator_mem j) hpos with
        hz | ⟨e, he⟩
      · rw [hz, dpow_zero_eq_zero δ hn]
        exact ⟨0, Submodule.zero_mem _, fun _ ↦ ι.range.zero_mem⟩
      · refine ⟨_, δ.dpow_mem_grade hn hpos (he ▸ hC.generator_mem j), fun h ↦ absurd h ?_⟩
        rw [he, mul_right_comm, not_lt]
        exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)
  · rw [δ.dpow_null hpos]
    exact ⟨0, Submodule.zero_mem _, fun _ ↦ ι.range.zero_mem⟩

/-- In an extension by variables of degree $d$ every homogeneous element of degree $m < d$ is the
image of a homogeneous element of degree $m$ of the given algebra. -/
theorem IsSetVariableExtension.exists_coefficient_of_mem_grade_lt
    (hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι T d hd) {m : ℕ} (hm : m < d) {x : C}
    (hx : x ∈ Cᵢ m) : ∃ a : A, a ∈ Aᵢ m ∧ ι a = x := by
  let L (k : ℕ) : Submodule R C := if k < d then ι.range.toSubmodule else ⊤
  have hL {k : ℕ} {y : C} : y ∈ L k ↔ (k < d → y ∈ ι.range) := by
    unfold L
    split_ifs with h <;> simp [h]
  let W := componentSubring Cᵢ L (hL.2 fun _ ↦ ι.range.one_mem) fun i j y _ z _ hy hz ↦
    hL.2 fun h ↦ ι.range.mul_mem (hL.1 hy (by lia)) (hL.1 hz (by lia))
  have hW (y : C) : y ∈ W := by
    refine hC.mem_of_generators_mem W (fun a ↦ mem_componentSubring_iff.2 fun k ↦ hL.2 fun _ ↦ ?_)
      (fun j ↦ mem_componentSubring_of_mem_grade (hC.generator_mem j) (hL.2 fun h ↦ ?_))
      (fun j n ↦ ?_) y
    · exact gradedPart_algHom Aᵢ Cᵢ ι hC.coefficient_grade a k ▸ ι.mem_range_self _
    · exact absurd h (lt_irrefl d)
    · obtain ⟨k, hk, h⟩ := dpow_generator_mem_of_isSetVariableExtension Aᵢ γ Cᵢ δ ι T d hd hC j n
      exact mem_componentSubring_of_mem_grade hk (hL.2 h)
  obtain ⟨a, ha⟩ := hL.1 (mem_componentSubring_iff.1 (hW x) m) hm
  replace ha : ι a = x := ha.trans (gradedPart_of_mem_same Cᵢ hx)
  exact ⟨a, mem_grade_of_map_mem_grade Aᵢ Cᵢ ι hC.coefficient_grade hC.coefficient_injective m
    (ha ▸ hx), ha⟩

end OneStep

section Chain

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

variable {R : Type u} [CommRing R] (B : ℕ → GradedDPAlgebra.{u, v} R)
  (step : ∀ n : ℕ, GradedDPHom (B n) (B (n + 1)))
  {Jdx : ℕ → Type w} (V : (n : ℕ) → Jdx n → (B (n + 1)).carrier)
  (hV : ∀ n : ℕ, IsSetVariableExtension (B n).grade (B n).gamma (B (n + 1)).grade
    (B (n + 1)).gamma (step n).hom (V n) (n + 1) n.succ_pos)

include hV

/-- If $m \le n$, then every element of degree $m$ of $B_{n + 1}$ comes from an element of degree
$m$ of $B_n$. -/
theorem exists_step_eq_of_mem_grade {n m : ℕ} (hm : m ≤ n) {x : (B (n + 1)).carrier}
    (hx : x ∈ (B (n + 1)).grade m) :
    ∃ y : (B n).carrier, y ∈ (B n).grade m ∧ (step n).hom y = x :=
  (hV n).exists_coefficient_of_mem_grade_lt (B n).grade (B n).gamma (B (n + 1)).grade
    (B (n + 1)).gamma (step n).hom (V n) (n + 1) n.succ_pos (by lia) hx

/-- If $m \le k$, then every element of degree $m$ of $B_k$ comes from an element of degree $m$ of
$B_m$. -/
theorem exists_chainMap_eq_of_mem_grade {m k : ℕ} (h : m ≤ k) {x : (B k).carrier}
    (hx : x ∈ (B k).grade m) :
    ∃ y : (B m).carrier, y ∈ (B m).grade m ∧ (chainMap B step h).hom y = x := by
  induction h with
  | refl => exact ⟨x, hx, chainMap_hom_self B step m x⟩
  | @step l hl ih =>
      obtain ⟨z, hz, hzx⟩ := exists_step_eq_of_mem_grade B step V hV hl hx
      obtain ⟨y, hy, hyz⟩ := ih hz
      exact ⟨y, hy, (chainMap_hom_succ B step hl _ y).trans (hyz ▸ hzx)⟩

/-- Every element of degree $m$ of the colimit comes from an element of degree $m$ of $B_m$. -/
theorem exists_chainColimitInclusion_eq_of_mem_grade (m : ℕ)
    {x : (chainColimit B step).carrier} (hx : x ∈ (chainColimit B step).grade m) :
    ∃ y : (B m).carrier, y ∈ (B m).grade m ∧ (chainColimitInclusion B step m).hom y = x := by
  obtain ⟨n, w, hw, hwx⟩ := (chainColimit_mem_grade_iff B step m x).1 hx
  have hnk : n ≤ max n m := le_max_left n m
  have hmk : m ≤ max n m := le_max_right n m
  obtain ⟨y, hy, hyw⟩ := exists_chainMap_eq_of_mem_grade B step V hV hmk
    ((chainMap B step hnk).map_grade m w hw)
  refine ⟨y, hy, ?_⟩
  rw [← chainColimitInclusion_chainMap B step hmk y, hyw,
    chainColimitInclusion_chainMap B step hnk w, hwx]

end Chain

end DividedPowers.TateResolution
