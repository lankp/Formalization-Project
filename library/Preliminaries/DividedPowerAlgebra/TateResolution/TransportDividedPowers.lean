/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/TransportDividedPowers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; new proofs.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.HomogeneousComponent

/-!
# Divided powers along an isomorphism of graded algebras

An isomorphism $e : A \to B$ of graded algebras carries divided powers $\gamma$ of $A$ to the
divided powers $e \circ \gamma_n \circ e^{-1}$ of $B$.

## Main definitions

* `DividedPowers.TateResolution.DividedPowerStructure.transport`: the divided powers of $B$.

## References

* [Stacks Project, Tag 09PG](https://stacks.math.columbia.edu/tag/09PG)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

variable {R : Type u} {A : Type v} {B : Type w}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

section Grading

variable (𝒜 : ℕ → Submodule R A) (ℬ : ℕ → Submodule R B)

/-- If an isomorphism of algebras preserves degrees, then so does its inverse. -/
theorem mem_grade_iff_of_mapsTo [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ (m : ℕ) (x : A), x ∈ 𝒜 m → e x ∈ ℬ m) (m : ℕ) (x : A) :
    x ∈ 𝒜 m ↔ e x ∈ ℬ m :=
  ⟨he m x, mem_grade_of_map_mem_grade 𝒜 ℬ e.toAlgHom he e.injective m⟩

variable (e : A ≃ₐ[R] B) (he : ∀ (m : ℕ) (x : A), x ∈ 𝒜 m ↔ e x ∈ ℬ m)

include he

private theorem mem_iSup_grade_equiv_iff (s : ℕ → ℕ) (y : B) :
    y ∈ ⨆ d, ℬ (s d) ↔ e.symm y ∈ ⨆ d, 𝒜 (s d) := by
  refine ⟨map_mem_iSup_grade ℬ 𝒜 s e.symm fun m y hy ↦ (he m _).2 ?_, fun hy ↦ ?_⟩
  · rwa [e.apply_symm_apply]
  · simpa using map_mem_iSup_grade 𝒜 ℬ s e (fun m x ↦ (he m x).1) hy

/-- An element lies in the even part if and only if its inverse image does. -/
theorem mem_evenPart_equiv_iff (y : B) : y ∈ evenPart ℬ ↔ e.symm y ∈ evenPart 𝒜 :=
  mem_iSup_grade_equiv_iff 𝒜 ℬ e he (fun d ↦ 2 * d) y

/-- An element lies in the positive even part if and only if its inverse image does. -/
theorem mem_positiveEvenPart_equiv_iff (y : B) :
    y ∈ positiveEvenPart ℬ ↔ e.symm y ∈ positiveEvenPart 𝒜 :=
  mem_iSup_grade_equiv_iff 𝒜 ℬ e he (fun d ↦ 2 * (d + 1)) y

end Grading

variable {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  [IsStrictlyGradedComm 𝒜] [IsStrictlyGradedComm ℬ]

/-- The divided powers $e \circ \gamma_n \circ e^{-1}$ of $B$ for an isomorphism $e : A \to B$ of
graded algebras and divided powers $\gamma$ of $A$. -/
noncomputable def DividedPowerStructure.transport (γ : DividedPowerStructure 𝒜)
    (e : A ≃ₐ[R] B) (he : ∀ (m : ℕ) (x : A), x ∈ 𝒜 m ↔ e x ∈ ℬ m) :
    DividedPowerStructure ℬ where
  dpow n y := e (γ.dpow n (e.symm y))
  dpow_null hy := by
    rw [γ.dpow_null fun h ↦ hy ((mem_positiveEvenPart_equiv_iff 𝒜 ℬ e he _).mpr h), map_zero]
  dpow_zero hy := by
    rw [γ.dpow_zero ((mem_positiveEvenPart_equiv_iff 𝒜 ℬ e he _).mp hy), map_one]
  dpow_one hy := by
    rw [γ.dpow_one ((mem_positiveEvenPart_equiv_iff 𝒜 ℬ e he _).mp hy), e.apply_symm_apply]
  dpow_mem hn hy := by
    refine (mem_positiveEvenPart_equiv_iff 𝒜 ℬ e he _).mpr ?_
    rw [e.symm_apply_apply]
    exact γ.dpow_mem hn ((mem_positiveEvenPart_equiv_iff 𝒜 ℬ e he _).mp hy)
  dpow_mem_grade hn hy hyg := by
    refine (he _ _).mp (γ.dpow_mem_grade hn
      ((mem_positiveEvenPart_equiv_iff 𝒜 ℬ e he _).mp hy) ?_)
    refine (he _ _).mpr ?_
    rwa [e.apply_symm_apply]
  dpow_mul hy := by
    rw [← map_mul, γ.dpow_mul ((mem_positiveEvenPart_equiv_iff 𝒜 ℬ e he _).mp hy), map_mul,
      map_natCast]
  dpow_mul_even hn hx hy := by
    rw [map_mul, γ.dpow_mul_even hn ((mem_evenPart_equiv_iff 𝒜 ℬ e he _).mp hx)
      ((mem_positiveEvenPart_equiv_iff 𝒜 ℬ e he _).mp hy), map_mul, map_pow,
      e.apply_symm_apply]
  dpow_mul_odd hn hx hy := by
    rw [map_mul, γ.dpow_mul_odd hn ((he _ _).mpr (by rwa [e.apply_symm_apply]))
      ((he _ _).mpr (by rwa [e.apply_symm_apply])), map_zero]
  dpow_add hx hy := by
    rw [map_add, γ.dpow_add ((mem_positiveEvenPart_equiv_iff 𝒜 ℬ e he _).mp hx)
      ((mem_positiveEvenPart_equiv_iff 𝒜 ℬ e he _).mp hy), map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ map_mul _ _ _
  dpow_dpow hm hn hx := by
    rw [e.symm_apply_apply, γ.dpow_dpow hm hn
      ((mem_positiveEvenPart_equiv_iff 𝒜 ℬ e he _).mp hx), map_mul, map_natCast]

/-- The divided powers of $B$ are $e \circ \gamma_n \circ e^{-1}$. -/
@[simp]
theorem DividedPowerStructure.transport_dpow (γ : DividedPowerStructure 𝒜)
    (e : A ≃ₐ[R] B) (he : ∀ (m : ℕ) (x : A), x ∈ 𝒜 m ↔ e x ∈ ℬ m) (n : ℕ) (y : B) :
    (γ.transport e he).dpow n y = e (γ.dpow n (e.symm y)) := rfl

end DividedPowers.TateResolution
