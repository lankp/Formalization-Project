/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/HomDifferential.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; new proofs.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation

/-!
# Homomorphisms out of a set-variable extension and differentials

A homomorphism of graded algebras with divided powers and differentials, defined on an extension by
a set of variables, commutes with the differentials if it does so on the coefficients and on the
variables.

## Main results

* `DividedPowers.TateResolution.IsSetVariableExtension.algHom_comm_differential`: this statement.

## References

* [Stacks Project, Tag 09PJ](https://stacks.math.columbia.edu/tag/09PJ)
* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
* [Stacks Project, Tag 0GZ4](https://stacks.math.columbia.edu/tag/0GZ4)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w y z

variable {R : Type u} {A : Type v} {C : Type z} {D : Type y} {J : Type w}
  [CommRing R] [Ring A] [Algebra R A] [Ring C] [Algebra R C] [Ring D] [Algebra R D]
  {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
  {γ : DividedPowerStructure Aᵢ}
  {Cᵢ : ℕ → Submodule R C} [GradedAlgebra Cᵢ] [IsStrictlyGradedComm Cᵢ]
  {δ : DividedPowerStructure Cᵢ}
  {Dᵢ : ℕ → Submodule R D} [GradedAlgebra Dᵢ] [IsStrictlyGradedComm Dᵢ]
  {ε : DividedPowerStructure Dᵢ}
  {ι : A →ₐ[R] C} {T : J → C} {deg : ℕ} {hdeg : 0 < deg}

private theorem algHom_comm_differential_dpow {dC : C →ₗ[R] C} {dD : D →ₗ[R] D}
    (hdgaC : IsDifferentialGradedAlgebra Cᵢ dC) (hdgaD : IsDifferentialGradedAlgebra Dᵢ dD)
    (hcompC : IsCompatibleWithDifferential δ dC) (hcompD : IsCompatibleWithDifferential ε dD)
    (G : C →ₐ[R] D) (hgrade : ∀ (m : ℕ) (x : C), x ∈ Cᵢ m → G x ∈ Dᵢ m)
    (hdpow : ∀ (n : ℕ) (x : C), x ∈ positiveEvenPart Cᵢ → ε.dpow n (G x) = G (δ.dpow n x))
    {x : C} (hx : G (dC x) = dD (G x)) (n : ℕ) :
    G (dC (δ.dpow n x)) = dD (G (δ.dpow n x)) := by
  by_cases hpos : x ∈ positiveEvenPart Cᵢ
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [δ.dpow_zero hpos, hdgaC.d_grade_zero (SetLike.one_mem_graded Cᵢ), map_zero, map_one,
        hdgaD.d_grade_zero (SetLike.one_mem_graded Dᵢ)]
    · rw [hcompC.d_dpow hn hpos, map_mul, hx, ← hdpow _ x hpos, ← hdpow n x hpos,
        hcompD.d_dpow hn (ringHom_mem_positiveEvenPart Cᵢ Dᵢ G hgrade hpos)]
  · rw [δ.dpow_null hpos, map_zero, map_zero, map_zero]

/-- Let $C$ be the extension of $A$ by variables $T_j$. A homomorphism $G : C \to D$ of graded
algebras with divided powers commutes with the differentials if it does so on $A$ and on the $T_j$.
-/
theorem IsSetVariableExtension.algHom_comm_differential
    (hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι T deg hdeg)
    {dC : C →ₗ[R] C} {dD : D →ₗ[R] D}
    (hdgaC : IsDifferentialGradedAlgebra Cᵢ dC)
    (hdgaD : IsDifferentialGradedAlgebra Dᵢ dD)
    (hcompC : IsCompatibleWithDifferential δ dC)
    (hcompD : IsCompatibleWithDifferential ε dD)
    (G : C →ₐ[R] D)
    (hgrade : ∀ (m : ℕ) (x : C), x ∈ Cᵢ m → G x ∈ Dᵢ m)
    (hdpow : ∀ (n : ℕ) (x : C), x ∈ positiveEvenPart Cᵢ → ε.dpow n (G x) = G (δ.dpow n x))
    (hcoeff : ∀ a : A, G (dC (ι a)) = dD (G (ι a)))
    (hgen : ∀ j : J, G (dC (T j)) = dD (G (T j)))
    (x : C) : G (dC x) = dD (G x) := by
  let E : C →+ D := (G.toLinearMap ∘ₗ dC - dD ∘ₗ G.toLinearMap).toAddMonoidHom
  have hE {z : C} : E z = 0 ↔ G (dC z) = dD (G z) := sub_eq_zero
  refine hE.1 (eq_zero_of_twisted_graded_leibniz hC G.toRingHom E (fun z hz ↦ hE.2 ?_)
    (fun i k z w hz hw ↦ ?_) (fun a ↦ hE.2 (hcoeff a)) (fun j ↦ hE.2 (hgen j))
    (fun j n ↦ hE.2 (algHom_comm_differential_dpow hdgaC hdgaD hcompC hcompD G hgrade hdpow
      (hgen j) n)) x)
  · rw [hdgaC.d_grade_zero hz, map_zero, hdgaD.d_grade_zero (hgrade 0 z hz)]
  · change G (dC (z * w)) - dD (G (z * w)) = (G (dC z) - dD (G z)) * G w +
      (-1 : D) ^ i * (G z * (G (dC w) - dD (G w)))
    rw [hdgaC.leibniz hz hw, map_mul, hdgaD.leibniz (hgrade i z hz) (hgrade k w hw), map_add,
      map_smul, map_mul, map_mul, neg_one_pow_smul, neg_one_pow_smul, sub_mul, mul_sub, mul_sub]
    abel

end DividedPowers.TateResolution
