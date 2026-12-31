/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TwistCechCases.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.MiddleDegrees
public import SchemeTheory.CohomologyOfSchemes.TopDuality

/-!
# The Čech cohomology of a twisting sheaf

Let `R` be a ring and `n = m + 1`.

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.topCochainEquiv`: the Čech cochains of degree `n` of `𝒪(d)` are
  the sections over `D₊(T₀ ⋯ Tₙ)`.
* `DCAG.ProjectiveSpace.Cohomology.laurentCechCohomologyTopEquiv`: the Čech cohomology in degree `n`
  is the dual of the part of degree `-n - 1 - d` of `R[T₀, …, Tₙ]`.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.range_laurentCechDiffRestrict_of_ne`: the Čech cohomology
  vanishes in the degrees other than `0` and `n`.

## References

* [Stacks Project, Tag 01XU](https://stacks.math.columbia.edu/tag/01XU)
-/

@[expose] public noncomputable section

open Finsupp

universe u

namespace DCAG.ProjectiveSpace.Cohomology

variable {R : Type u} [CommRing R] {n : ℕ} {d : ℤ} {q : ℕ}

/-! ### The degree-`n` cochains are the sections on the total intersection -/

/-- A set of `n + 1` of the indices `0, …, n` contains all of them. -/
theorem eq_univ_of_card_eq (S : Finset (Fin (n + 1))) (hS : S.card = n + 1) :
    S = Finset.univ := by
  rw [← Finset.card_eq_iff_eq_univ]
  simpa using hS

/-- The homomorphism from the Čech cochains of degree `n` of `𝒪(d)` to the sections over `D₊(T₀ ⋯
Tₙ)`, the value at the set of all indices. -/
def topCochainMap (R : Type u) [CommRing R] (m : ℕ) (d : ℤ) :
    laurentCechCochains R (m + 1) d (m + 1) →ₗ[R]
      twistChart R (m + 1) d (Set.univ : Set (Fin (m + 1 + 1))) where
  toFun c := ⟨(c : LaurentCochain R (m + 1)) Finset.univ, by
    have h := (mem_laurentCechCochains.1 c.2).1 Finset.univ
    rwa [Finset.coe_univ] at h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of `topCochainMap` is the value at the set of all indices. -/
@[simp]
theorem coe_topCochainMap_apply (m : ℕ) (c : laurentCechCochains R (m + 1) d (m + 1)) :
    (topCochainMap R m d c : (Fin (m + 1 + 1) → ℤ) →₀ R)
      = (c : LaurentCochain R (m + 1)) Finset.univ :=
  rfl

/-- The isomorphism of the Čech cochains of degree `n` of `𝒪(d)` with the sections over `D₊(T₀ ⋯
Tₙ)`. -/
def topCochainEquiv (R : Type u) [CommRing R] (m : ℕ) (d : ℤ) :
    laurentCechCochains R (m + 1) d (m + 1) ≃ₗ[R]
      twistChart R (m + 1) d (Set.univ : Set (Fin (m + 1 + 1))) := by
  classical
  refine LinearEquiv.ofBijective (topCochainMap R m d) ⟨fun c₁ c₂ h => ?_, fun x => ?_⟩
  · refine Subtype.ext (funext fun S => ?_)
    by_cases hS : S.card = m + 1 + 1
    · rw [eq_univ_of_card_eq S hS]
      exact congrArg (fun y : twistChart R (m + 1) d (Set.univ : Set (Fin (m + 1 + 1))) =>
        (y : (Fin (m + 1 + 1) → ℤ) →₀ R)) h
    · rw [(mem_laurentCechCochains.1 c₁.2).2 S hS, (mem_laurentCechCochains.1 c₂.2).2 S hS]
  · refine ⟨⟨fun S => if S = Finset.univ then (x : (Fin (m + 1 + 1) → ℤ) →₀ R) else 0,
      ⟨fun S => ?_, fun S hS => ?_⟩⟩, ?_⟩
    · change (if S = Finset.univ then (x : (Fin (m + 1 + 1) → ℤ) →₀ R) else 0)
        ∈ twistChart R (m + 1) d (S : Set (Fin (m + 1 + 1)))
      by_cases hS : S = Finset.univ
      · rw [ite_eq_left hS, hS, Finset.coe_univ]
        exact x.2
      · rw [ite_eq_right hS]
        exact zero_mem _
    · change (if S = Finset.univ then (x : (Fin (m + 1 + 1) → ℤ) →₀ R) else 0) = 0
      refine ite_eq_right fun hSu => hS ?_
      rw [hSu, Finset.card_univ, Fintype.card_fin]
    · exact Subtype.ext (by simp)

/-! ### The top-degree Čech cohomology -/

/-- The value of `topCochainEquiv` is the value at the set of all indices. -/
@[simp]
theorem coe_topCochainEquiv_apply (m : ℕ) (c : laurentCechCochains R (m + 1) d (m + 1)) :
    (topCochainEquiv R m d c : (Fin (m + 1 + 1) → ℤ) →₀ R)
      = (c : LaurentCochain R (m + 1)) Finset.univ :=
  rfl

/-- Under `topCochainEquiv` the Čech differential from degree `n - 1` is `laurentTopCechDiff`. -/
theorem coe_topCochainEquiv_laurentCechDiffRestrict (m : ℕ)
    (b : laurentCechCochains R (m + 1) d m) :
    (topCochainEquiv R m d (laurentCechDiffRestrict R (m + 1) d m b) :
        (Fin (m + 1 + 1) → ℤ) →₀ R)
      = laurentTopCechDiff R m d b :=
  rfl

/-- Under `topCochainEquiv` the image of the Čech differential from degree `n - 1` is the image of
`topCechDiff`. -/
theorem map_range_laurentCechDiffRestrict_top (R : Type u) [CommRing R] (m : ℕ) (d : ℤ) :
    Submodule.map (topCochainEquiv R m d).toLinearMap
        (LinearMap.range (laurentCechDiffRestrict R (m + 1) d m))
      = (LinearMap.range (topCechDiff R (m + 1) d)).comap
          (twistChart R (m + 1) d (Set.univ : Set (Fin (m + 1 + 1)))).subtype := by
  rw [← range_laurentTopCechDiff R m d]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, ⟨b, rfl⟩, rfl⟩
    exact ⟨b, (coe_topCochainEquiv_laurentCechDiffRestrict m b).symm⟩
  · obtain ⟨b, hb⟩ := Submodule.mem_comap.1 hx
    exact ⟨laurentCechDiffRestrict R (m + 1) d m b, ⟨b, rfl⟩,
      Subtype.ext ((coe_topCochainEquiv_laurentCechDiffRestrict m b).trans hb)⟩

/-- For `n = m + 1`, the isomorphism of the Čech cohomology of `𝒪(d)` in degree `n` with the dual of
the part of degree `-n - 1 - d` of `R[T₀, …, Tₙ]`. -/
def laurentCechCohomologyTopEquiv (R : Type u) [CommRing R] (m : ℕ) (d : ℤ) :
    (laurentCechCochains R (m + 1) d (m + 1) ⧸
        LinearMap.range (laurentCechDiffRestrict R (m + 1) d m)) ≃ₗ[R]
      (twistChart R (m + 1) (-d - (((m + 1 : ℕ) : ℤ) + 1)) (∅ : Set (Fin (m + 1 + 1)))
        →ₗ[R] R) :=
  (Submodule.Quotient.equiv _ _ (topCochainEquiv R m d)
      (map_range_laurentCechDiffRestrict_top R m d)).trans
    (topCechCohomologyDualEquiv R (m + 1) d)

/-! ### The vanishing degrees, uniformly -/

/-- For `q + 1 ≠ n`, the Čech complex of `𝒪(d)` is exact in degree `q + 1`. -/
theorem range_laurentCechDiffRestrict_of_ne (hq : q + 1 ≠ n) :
    LinearMap.range (laurentCechDiffRestrict R n d q)
      = LinearMap.ker (laurentCechDiffRestrict R n d (q + 1)) := by
  rcases lt_or_gt_of_ne hq with h | h
  · exact range_laurentCechDiffRestrict (by lia)
  · have hbot : laurentCechCochains R n d (q + 1) = ⊥ := laurentCechCochains_eq_bot (by lia)
    have := Submodule.subsingleton_iff_eq_bot.2 hbot
    exact Subsingleton.elim _ _

end DCAG.ProjectiveSpace.Cohomology

end
