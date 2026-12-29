/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/GradeBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.FreeGrade

/-!
# Monotone bases for the homogeneous pieces of a variable extension

A directed union of free submodules need not be free, but it is free when the members carry a
*monotone family of bases*. We construct bases of the homogeneous pieces of the one-variable
extensions of a graded algebra: the degree-zero base case, the odd (exterior) step, and the even
(divided-power) step. Each step keeps the old basis *pointwise*: the degree-`m` basis of the
extension contains the image of the degree-`m` basis of the coefficient algebra under the
coefficient embedding, and the remaining elements involve the new variable.

## Main definitions

* `DividedPowers.TateResolution.OddVariableExtension.inclusionLinearMap` and
  `generatorMulLinearMap` — the two `R`-linear maps whose images split a homogeneous piece of an
  odd variable extension.

## Main results

* `DividedPowers.TateResolution.OddVariableExtension.grade_eq_sup_map` — a homogeneous piece of
  an odd variable extension is the join of the images of the two linear maps.
* `DividedPowers.TateResolution.EvenVariableAlgebra.grade_eq_iSup_map` — a homogeneous piece of
  an even variable extension is the join of the images of the divided-power monomials.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

section Odd

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

open OddVariableExtension

attribute [local implicit_reducible] TwistedModule

namespace OddVariableExtension

/-- The coefficient embedding of an odd variable extension, as an `R`-linear map. -/
public noncomputable def inclusionLinearMap (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d : ℕ) :
    A →ₗ[R] OddVariableExtension Aᵢ d :=
  (inclusionAlgHom Aᵢ d).toLinearMap

/-- The coefficient embedding of an odd variable extension followed by multiplication by the new
variable, as an `R`-linear map. Its image is the shifted part of the extension. -/
public noncomputable def generatorMulLinearMap (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    (d : ℕ) :
    A →ₗ[R] OddVariableExtension Aᵢ d :=
  (LinearMap.mulRight R (generator Aᵢ d)).comp (inclusionAlgHom Aᵢ d).toLinearMap

/-- A homogeneous piece of an odd variable extension is the join of the degree-`m` piece of the
coefficient algebra and the degree-`m - d` piece multiplied by the new variable, the latter
being zero below the degree of the variable. -/
public theorem grade_eq_sup_map (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] (d m : ℕ) :
    grade Aᵢ d m = (Aᵢ m).map (inclusionLinearMap Aᵢ d) ⊔
      (if d ≤ m then Aᵢ (m - d) else ⊥).map (generatorMulLinearMap Aᵢ d) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨h1, h2⟩ := (mem_grade_iff Aᵢ d m x).mp hx
    rw [← inclusion_fst_add_inclusion_snd_mul_generator Aᵢ d x]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨x.fst, h1, rfl⟩)
      (Submodule.mem_sup_right ⟨show A from x.snd, h2, rfl⟩)
  · refine sup_le ?_ ?_
    · exact Submodule.map_le_iff_le_comap.2 fun a ha => inclusion_mem_grade Aᵢ d m ha
    · rw [Submodule.map_le_iff_le_comap]
      intro a ha
      change generatorMulLinearMap Aᵢ d a ∈ grade Aᵢ d m
      by_cases hdm : d ≤ m
      · have ha' : a ∈ Aᵢ (m - d) := by
          rwa [ite_eq_left hdm] at ha
        have h : inclusion Aᵢ d a * generator Aᵢ d ∈ grade Aᵢ d (m - d + d) :=
          mul_mem_grade Aᵢ d (inclusion_mem_grade Aᵢ d (m - d) ha')
            (generator_mem_grade Aᵢ d)
        rwa [show m - d + d = m by lia] at h
      · have ha' : a = 0 := by
          rwa [ite_eq_right hdm, Submodule.mem_bot] at ha
        rw [ha', map_zero]
        exact Submodule.zero_mem _

end OddVariableExtension

end Odd

section Even

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

namespace EvenVariableAlgebra

/-- A homogeneous piece of an even variable extension is the join, over the exponents `n` of the
new variable, of the images of the degree-`m - n * d` pieces of the coefficient algebra. -/
public theorem grade_eq_iSup_map (𝒜 : ℕ → Submodule R A) (d m : ℕ) :
    grade 𝒜 d m =
      ⨆ n : ℕ, (if n * d ≤ m then 𝒜 (m - n * d) else ⊥).map
        (monomialLinearMap (R := R) n) := by
  apply le_antisymm
  · intro x hx
    rw [← sum_monomial x]
    exact Submodule.sum_mem _ fun n _ =>
      Submodule.mem_iSup_of_mem n ⟨x.coeff n, (mem_grade_iff 𝒜 d m x).mp hx n, rfl⟩
  · refine iSup_le fun n => Submodule.map_le_iff_le_comap.2 fun a ha => ?_
    change monomial n a ∈ grade 𝒜 d m
    rwa [monomial_mem_grade_iff]

end EvenVariableAlgebra

end Even

end DividedPowers.TateResolution

end
