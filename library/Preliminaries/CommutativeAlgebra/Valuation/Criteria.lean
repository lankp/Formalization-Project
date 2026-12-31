/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Valuation/Criteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Criteria for valuation rings

## Main results

* `isNoetherianRing_iff_isDiscreteValuationRing_or_isField`: a valuation ring is Noetherian if and
  only if it is a discrete valuation ring or a field.

The other criteria are in Mathlib and receive their tags here.

## References

* [Stacks Project, Tag 00II](https://stacks.math.columbia.edu/tag/00II)
-/

@[expose] public section

add_to_stacks 00IB ValuationRing.iff_isInteger_or_isInteger

add_to_stacks 052K "the hypothesis, as a structure" ValuationSubring
add_to_ega "II 7.1.1" ValuationSubring
add_to_stacks 052K "it is a valuation ring" ValuationSubring.instValuationRingSubtypeMem
add_to_stacks 052K "with fraction field `K`" ValuationSubring.instIsFractionRingSubtypeMem

add_to_stacks 090Q ValuationRing.iff_local_bezout_domain
add_to_stacks 090Q "every finitely generated ideal is principal" IsBezout.isPrincipal_of_FG

/-- A valuation ring is Noetherian if and only if it is a discrete valuation ring
or a field. -/
@[stacks 00II, ega "II 7.1.6" "valuation ring ⇒ DVR"]
theorem isNoetherianRing_iff_isDiscreteValuationRing_or_isField
    (A : Type*) [CommRing A] [IsDomain A] [ValuationRing A] :
    IsNoetherianRing A ↔ IsDiscreteValuationRing A ∨ IsField A := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · by_cases hF : IsField A
    · exact .inr hF
    have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_isNoetherianRing_of_isBezout
    exact .inl ⟨fun heq ↦ hF (IsLocalRing.isField_iff_maximalIdeal_eq.mpr heq)⟩
  · rintro (_ | hF)
    · infer_instance
    let := hF.toField
    infer_instance
