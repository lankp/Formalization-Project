/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableDerivation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the proof uses the mapping property
of the extension instead of its stages.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Derivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Basic

/-!
# Derivations on an extension by a set of divided power variables

Let $C$ be the extension of the graded algebra with divided powers $A$ by variables $T_j$ of degree
$d$. A graded derivation of $A$ that is compatible with the divided powers extends to $C$, and the
values at the variables can be chosen freely in $A_{d - 1}$.

## Main results

* `DividedPowers.TateResolution.existsUnique_gradedDerivation_setVariableExtension`: existence and
  uniqueness of the extension.

## References

* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
* [Stacks Project, Tag 09PM](https://stacks.math.columbia.edu/tag/09PM)
-/

public section

namespace DividedPowers.TateResolution

universe u v w z

open OddVariableExtension

section

variable {R : Type u} {A : Type v} {C : Type z} {J : Type w} [CommRing R] [Ring A] [Algebra R A]
  [Ring C] [Algebra R C] {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
  {γ : DividedPowerStructure Aᵢ} {Cᵢ : ℕ → Submodule R C} [GradedAlgebra Cᵢ]
  [IsStrictlyGradedComm Cᵢ] {δ : DividedPowerStructure Cᵢ} {ι : A →ₐ[R] C} {T : J → C} {d : ℕ}
  {hd : 0 < d} (hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι T d hd) (dA : A →ₗ[R] A)
  [IsGradedDerivation Aᵢ dA] [IsCompatibleWithDifferential γ dA] {ev : J → A}
  (hev : ∀ j : J, ev j ∈ Aᵢ (d - 1))

include hev in
private theorem existsUnique_ringHom_oddVariableExtension :
    ∃! G : C →+* OddVariableExtension Cᵢ 1,
      (∀ a : A, G (ι a) = derivationAlgHom Aᵢ Cᵢ ι hC.coefficient_grade dA a) ∧
      (∀ j : J, G (T j) = (coefficients Cᵢ 1).symm (T j, signRingHom Cᵢ 1 (ι (ev j)))) ∧
      (∀ (m : ℕ) (x : C), x ∈ Cᵢ m → G x ∈ grade Cᵢ 1 m) ∧
      (∀ (n : ℕ) (x : C), x ∈ positiveEvenPart Cᵢ →
        (oddVariableDividedPowerStructure Cᵢ δ 1 one_pos odd_one).dpow n (G x) =
          G (δ.dpow n x)) := by
  refine hC.existsUnique_ringHom (grade Cᵢ 1) _ (derivationAlgHom Aᵢ Cᵢ ι _ dA).toRingHom _
    (derivationAlgHom_mem_grade Aᵢ Cᵢ ι _ dA)
    (derivationAlgHom_dpow Aᵢ Cᵢ ι _ dA γ δ hC.coefficient_dpow) fun j ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact (mem_grade_succ_iff_coefficients Cᵢ m _).2
    ⟨hC.generator_mem j, signRingHom_mem Cᵢ 1 m (hC.coefficient_grade _ _ (hev j))⟩

include hC in
private theorem fstAlgHom_comp_eq_id {g : C →ₐ[R] OddVariableExtension Cᵢ 1}
    (hgι : ∀ a, (coefficients Cᵢ 1 (g (ι a))).1 = ι a)
    (hgT : ∀ j, (coefficients Cᵢ 1 (g (T j))).1 = T j)
    (hggr : ∀ (m : ℕ) (x : C), x ∈ Cᵢ m → g x ∈ grade Cᵢ 1 m)
    (hgdp : ∀ (n : ℕ) (x : C), x ∈ positiveEvenPart Cᵢ →
      (oddVariableDividedPowerStructure Cᵢ δ 1 one_pos odd_one).dpow n (g x) = g (δ.dpow n x)) :
    (fstAlgHom Cᵢ).comp g = AlgHom.id R C :=
  AlgHom.toRingHom_injective <| (hC.existsUnique_ringHom Cᵢ δ ι.toRingHom T hC.coefficient_grade
    hC.coefficient_dpow hC.generator_mem).unique
    ⟨hgι, hgT, fun m x hx ↦ fstAlgHom_mem Cᵢ m _ (hggr m x hx), fun n x hx ↦
      (fstAlgHom_dpow Cᵢ δ n _ (ringHom_mem_positiveEvenPart Cᵢ _ g hggr hx)).trans
        (congrArg (fstAlgHom Cᵢ) (hgdp n x hx))⟩
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ hx ↦ hx, fun _ _ _ ↦ rfl⟩

end

/-- Let $C$ be the extension of $A$ by the variables $T_j$ of degree $d$, let $d_A$ be a graded
derivation of $A$ that is compatible with the divided powers, and $e_j \in A_{d - 1}$. There is a
unique graded derivation $D$ of $C$ that extends $d_A$, is compatible with the divided powers and
has $D(T_j) = e_j$. -/
theorem existsUnique_gradedDerivation_setVariableExtension
    {R : Type u} {A : Type v} {C : Type z} {J : Type w}
    [CommRing R] [Ring A] [Algebra R A] [Ring C] [Algebra R C]
    (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
    (γ : DividedPowerStructure Aᵢ)
    (Cᵢ : ℕ → Submodule R C) [GradedAlgebra Cᵢ] [IsStrictlyGradedComm Cᵢ]
    (δ : DividedPowerStructure Cᵢ)
    (ι : A →ₐ[R] C) (T : J → C) (d : ℕ) (hd : 0 < d)
    (hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι T d hd)
    (dA : A →ₗ[R] A) [IsGradedDerivation Aᵢ dA] [IsCompatibleWithDifferential γ dA]
    (ev : J → A) (hev : ∀ j : J, ev j ∈ Aᵢ (d - 1)) :
    ∃! D : C →ₗ[R] C,
      IsGradedDerivation Cᵢ D ∧ (∀ a : A, D (ι a) = ι (dA a)) ∧
        (∀ j : J, D (T j) = ι (ev j)) ∧ IsCompatibleWithDifferential δ D := by
  obtain ⟨G, ⟨hGι, hGT, hGgr, hGdp⟩, hGu⟩ := existsUnique_ringHom_oddVariableExtension hC dA hev
  let g : C →ₐ[R] OddVariableExtension Cᵢ 1 := { G with
    commutes' r := by
      rw [← ι.commutes r]
      exact (hGι _).trans ((derivationAlgHom Aᵢ Cᵢ ι hC.coefficient_grade dA).commutes r) }
  have hσ (x : C) : signRingHom Cᵢ 1 (signRingHom Cᵢ 1 x) = x := signRingHom_involutive Cᵢ 1 x
  have hσι (a : A) : ι (signRingHom Aᵢ 1 a) = signRingHom Cᵢ 1 (ι a) :=
    algHom_signRingHom Aᵢ Cᵢ ι hC.coefficient_grade 1 a
  obtain ⟨D, hD, hDδ, hDg⟩ := exists_derivation_of_algHom δ g hGgr hGdp
    (fstAlgHom_comp_eq_id hC (fun a ↦ congrArg (fun x ↦ (coefficients Cᵢ 1 x).1) (hGι a))
      (fun j ↦ congrArg (fun x ↦ (coefficients Cᵢ 1 x).1) (hGT j)) hGgr hGdp)
  refine ⟨D, ⟨hD, fun a ↦ ?_, fun j ↦ ?_, hDδ⟩, fun D' ⟨hD', hι', hT', hδ'⟩ ↦
    LinearMap.ext fun x ↦ ?_⟩
  · rw [hDg, show g (ι a) = _ from hGι a, coefficients_derivationAlgHom, hσι, hσ]
  · rw [hDg, show g (T j) = _ from hGT j, LinearEquiv.apply_symm_apply, hσ]
  · have h := hGu (derivationAlgHom Cᵢ Cᵢ (AlgHom.id R C) (fun _ _ hx ↦ hx) D').toRingHom
      ⟨fun a ↦ (coefficients Cᵢ 1).injective (Prod.ext rfl ?_),
        fun j ↦ (coefficients Cᵢ 1).injective (Prod.ext rfl ?_),
        derivationAlgHom_mem_grade Cᵢ Cᵢ _ _ D',
        derivationAlgHom_dpow Cᵢ Cᵢ _ _ D' δ δ fun _ _ _ ↦ rfl⟩
    · rw [hDg, show g x = _ from (DFunLike.congr_fun h x).symm]
      exact (hσ _).symm
    · exact (congrArg _ (hι' a)).trans (hσι _).symm
    · exact congrArg (signRingHom Cᵢ 1) (hT' j)

end DividedPowers.TateResolution
