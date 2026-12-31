/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableDifferential.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; new proofs.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableDerivation

/-!
# The differential on an extension by a set of divided power variables

Let $C$ be the extension of the differential graded algebra with divided powers $A$ by variables
$T_j$ of degree $d$. The differential of $A$ extends to $C$ with $d(T_j) = e_j$ for all cycles
$e_j \in A_{d - 1}$.

## Main results

* `DividedPowers.TateResolution.existsUnique_differential_setVariableExtension`: existence and
  uniqueness of the differential.
* `DividedPowers.TateResolution.comp_self_mul`: the square of a graded derivation satisfies the
  Leibniz rule without signs.

## References

* [Stacks Project, Tag 09PM](https://stacks.math.columbia.edu/tag/09PM)
* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

public section

namespace DividedPowers.TateResolution

universe u v w z

section Square

variable {R : Type u} {C : Type v} [CommRing R] [Ring C] [Algebra R C]
  (Cᵢ : ℕ → Submodule R C) [GradedAlgebra Cᵢ] (D : C →ₗ[R] C) [IsGradedDerivation Cᵢ D]

include Cᵢ in
/-- For a graded derivation $D$ we have $D^2(xy) = D^2(x)y + xD^2(y)$. -/
theorem comp_self_mul (x y : C) : D (D (x * y)) = D (D x) * y + x * D (D y) := by
  rw [differential_mul_sign Cᵢ D, map_add, differential_mul_sign Cᵢ D, differential_mul_sign Cᵢ D,
    IsGradedDerivation.map_signRingHom Cᵢ D, signRingHom_involutive Cᵢ 1 x, neg_mul]
  abel

private theorem comp_self_dpow_eq_zero [IsStrictlyGradedComm Cᵢ] (δ : DividedPowerStructure Cᵢ)
    [IsCompatibleWithDifferential δ D] {t : C} (ht : D (D t) = 0) (n : ℕ) :
    D (D (δ.dpow n t)) = 0 := by
  by_cases hpos : t ∈ positiveEvenPart Cᵢ
  · have hodd := IsGradedDerivation.mem_oddPart Cᵢ D hpos
    obtain _ | _ | n := n
    · rw [δ.dpow_zero hpos, IsGradedDerivation.map_one_eq_zero Cᵢ D, map_zero]
    · rwa [δ.dpow_one hpos]
    · rw [IsCompatibleWithDifferential.d_dpow (γ := δ) (by lia) hpos, differential_mul_sign Cᵢ D,
        ht,
        Nat.add_sub_cancel, IsCompatibleWithDifferential.d_dpow (γ := δ) (by lia) hpos,
        signRingHom_eq_neg_oddPart Cᵢ hodd, ← mul_assoc, neg_mul,
        mul_self_eq_zero_of_mem_oddPart Cᵢ hodd]
      simp
  · rw [δ.dpow_null hpos, map_zero, map_zero]

end Square

variable {R : Type u} {A : Type v} {C : Type z} {J : Type w}
  [CommRing R] [Ring A] [Algebra R A] [Ring C] [Algebra R C]
  (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
  (γ : DividedPowerStructure Aᵢ)
  (Cᵢ : ℕ → Submodule R C) [GradedAlgebra Cᵢ] [IsStrictlyGradedComm Cᵢ]
  (δ : DividedPowerStructure Cᵢ)
  (ι : A →ₐ[R] C) (T : J → C) (d : ℕ) (hd : 0 < d)

/-- A graded derivation $D$ of $C$ that is compatible with the divided powers, extends the
differential of $A$ and maps the variables to cycles of $A$ has square zero. -/
theorem IsSetVariableExtension.differential_sq_eq_zero
    (hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι T d hd)
    (dA : A →ₗ[R] A) [IsDifferentialGradedAlgebra Aᵢ dA]
    (ev : J → A) (hcycle : ∀ j : J, dA (ev j) = 0)
    (D : C →ₗ[R] C) [IsGradedDerivation Cᵢ D] [IsCompatibleWithDifferential δ D]
    (hDι : ∀ a : A, D (ι a) = ι (dA a)) (hDT : ∀ j : J, D (T j) = ι (ev j))
    (x : C) : D (D x) = 0 := by
  let W : Subring C :=
    { carrier := {y | D (D y) = 0}
      zero_mem' := by simp
      one_mem' := by simp [IsGradedDerivation.map_one_eq_zero Cᵢ D]
      add_mem' := fun {y z} (hy : D (D y) = 0) (hz : D (D z) = 0) ↦ by simp [hy, hz]
      neg_mem' := fun {y} (hy : D (D y) = 0) ↦ by simp [hy]
      mul_mem' := fun {y z} (hy : D (D y) = 0) (hz : D (D z) = 0) ↦ by
        simp [comp_self_mul Cᵢ D, hy, hz] }
  have hT (j : J) : D (D (T j)) = 0 := by rw [hDT, hDι, hcycle, map_zero]
  refine hC.mem_of_generators_mem W (fun a ↦ ?_) hT (fun j ↦ comp_self_dpow_eq_zero Cᵢ D δ (hT j)) x
  change D (D (ι a)) = 0
  rw [hDι, hDι, IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := Aᵢ), map_zero]

/-- Let $C$ be the extension of $A$ by the variables $T_j$ of degree $d$, and $e_j \in A_{d - 1}$
cycles. There is a unique differential on $C$ that extends the differential of $A$, is compatible
with the divided powers and has $d(T_j) = e_j$. -/
@[stacks 09PM "set of variables"]
theorem existsUnique_differential_setVariableExtension
    (hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι T d hd)
    (dA : A →ₗ[R] A) [IsDifferentialGradedAlgebra Aᵢ dA] [IsCompatibleWithDifferential γ dA]
    (ev : J → A) (hev : ∀ j : J, ev j ∈ Aᵢ (d - 1)) (hcycle : ∀ j : J, dA (ev j) = 0) :
    ∃! D : C →ₗ[R] C,
      IsDifferentialGradedAlgebra Cᵢ D ∧ (∀ a : A, D (ι a) = ι (dA a)) ∧
        (∀ j : J, D (T j) = ι (ev j)) ∧ IsCompatibleWithDifferential δ D := by
  obtain ⟨D, hD, hDuniq⟩ := existsUnique_gradedDerivation_setVariableExtension Aᵢ γ Cᵢ δ ι T
    d hd hC dA ev hev
  let : IsGradedDerivation Cᵢ D := hD.1
  let : IsCompatibleWithDifferential δ D := hD.2.2.2
  refine ⟨D, ⟨IsGradedDerivation.of_d_sq_zero Cᵢ D (hC.differential_sq_eq_zero Aᵢ γ Cᵢ δ ι T d hd dA
    ev hcycle D hD.2.1 hD.2.2.1), hD.2.1, hD.2.2.1, hD.2.2.2⟩, fun D' hD' ↦ ?_⟩
  have : IsDifferentialGradedAlgebra Cᵢ D' := hD'.1
  exact hDuniq D' ⟨inferInstance, hD'.2.1, hD'.2.2.1, hD'.2.2.2⟩

end DividedPowers.TateResolution
