/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/RegularSequence/Depth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.DimensionCriterion
import Preliminaries.CommutativeAlgebra.Depth.Criteria
import Preliminaries.CommutativeAlgebra.Depth.Nakayama
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quotients of a Cohen–Macaulay local ring by a regular element

## Main results

* `exists_isRegular_length_eq_depth_of_cohenMacaulay`: a Cohen–Macaulay local ring has a regular
  sequence in its maximal ideal whose length is its depth.
* `cohenMacaulay_quotient_span_singleton_of_isSMulRegular`: the quotient of a Cohen–Macaulay local
  ring by a regular element of its maximal ideal is Cohen–Macaulay.
-/

@[expose] public section

open IsLocalRing

/-- A Noetherian local ring is Cohen–Macaulay if and only if it is a maximal Cohen–Macaulay module
over itself. -/
private theorem isCohenMacaulayLocalRing_iff (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] : IsCohenMacaulayLocalRing R ↔ Module.IsMaximalCohenMacaulay R R := by
  rw [IsCohenMacaulayLocalRing, IsCohenMacaulayModule, Module.IsMaximalCohenMacaulay,
    Module.depthSup_eq_depth _ _ (Module.maximalIdeal_smul_top_ne_top R),
    ← Module.supportDim_self_eq_ringKrullDim, Module.supportDim]

/-- A Cohen–Macaulay local ring `R` has an `R`-regular sequence in its maximal ideal whose length
is the depth of `R`. -/
@[ega "0 16.5.9" "special case"]
theorem exists_isRegular_length_eq_depth_of_cohenMacaulay {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (_hCM : IsCohenMacaulayLocalRing R) :
    ∃ ss : List R,
      (∀ x ∈ ss, x ∈ IsLocalRing.maximalIdeal R) ∧
        RingTheory.Sequence.IsRegular R ss ∧
        ((ss.length : ℕ∞) = Module.depthSup R (IsLocalRing.maximalIdeal R) R) := by
  have h := Module.maximalIdeal_smul_top_ne_top (R := R) R
  rw [Module.depthSup_eq_depth _ _ h]
  simpa using (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append
    (maximalIdeal R) R).2 h [] (by simp) (.nil R R)

/-- Let `R` be a Cohen–Macaulay local ring and let `r` be a nonzerodivisor in its maximal ideal.
Then `R ⧸ (r)` is Cohen–Macaulay. -/
@[ega "0 16.4.10" "(i), special case", ega "0 16.5.5" "special case", ega "0 16.5.6" "special case"]
theorem cohenMacaulay_quotient_span_singleton_of_isSMulRegular {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hCM : IsCohenMacaulayLocalRing R) {r : R}
    (hr : IsSMulRegular R r) (hrm : r ∈ IsLocalRing.maximalIdeal R)
    [IsLocalRing (R ⧸ Ideal.span {r})] : IsCohenMacaulayLocalRing (R ⧸ Ideal.span {r}) := by
  have hmem : ∀ x ∈ [r], x ∈ maximalIdeal R := by simpa using hrm
  have hreg : RingTheory.Sequence.IsRegular R [r] :=
    (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem).2
      ((RingTheory.Sequence.isWeaklyRegular_singleton_iff R r).2 hr)
  obtain ⟨_, h, -⟩ := (((isCohenMacaulayLocalRing_iff R).1
    hCM).isRegular_iff_ringKrullDim_add_length_eq_ringKrullDim [r] hmem).2 hreg |>.2 1 (by simp)
  rw [isCohenMacaulayLocalRing_iff]
  have aux : ∀ I : Ideal R, I = Ideal.span {r} → ∀ _ : IsLocalRing (R ⧸ I),
      Module.IsMaximalCohenMacaulay (R ⧸ I) (R ⧸ I) →
        Module.IsMaximalCohenMacaulay (R ⧸ Ideal.span {r}) (R ⧸ Ideal.span {r}) := by
    rintro _ rfl _ h; exact h
  exact aux _ (by simp) _ h
