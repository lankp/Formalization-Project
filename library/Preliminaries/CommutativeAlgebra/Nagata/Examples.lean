/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/Examples.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType

/-!
# Fields, `ℤ` and Dedekind domains in characteristic zero are Nagata

## Main results

* `isNagataRing_field_and_int_and_isDedekindDomain`: fields, `ℤ` and Dedekind domains of
  characteristic zero are Nagata rings.

## References

* [Stacks Project, Tag 0335](https://stacks.math.columbia.edu/tag/0335)
* [Stacks Project, Tag 032M](https://stacks.math.columbia.edu/tag/032M)
-/

@[expose] public section

universe u

namespace DCAG.Nagata.FieldAndDedekindDomain

/-- The quotient by a maximal ideal is N-2. -/
private theorem isJapaneseRing_quotient_of_isMaximal {R : Type u} [CommRing R] (p : Ideal R)
    [hp : p.IsMaximal] : IsJapaneseRing (R ⧸ p) :=
  isJapaneseRing_of_isField _ ((Ideal.Quotient.maximal_ideal_iff_isField_quotient p).mp hp)

/-- A Noetherian integrally closed domain of characteristic zero is N-2. -/
private theorem isJapaneseRing_of_isIntegrallyClosed (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [CharZero R] : IsJapaneseRing R :=
  (isN1_iff_isJapaneseRing_of_charZero R).mp (MonogenicN1.isN1_of_isIntegrallyClosed R)

/-- A Noetherian ring all of whose prime ideals are maximal is a Nagata ring. -/
private theorem isNagataRing_of_forall_isPrime_isMaximal (R : Type u) [CommRing R]
    [IsNoetherianRing R] (h : ∀ p : Ideal R, p.IsPrime → p.IsMaximal) : IsNagataRing R := by
  refine ⟨inferInstance, fun p hp ↦ ?_⟩
  have := h p hp
  exact isJapaneseRing_quotient_of_isMaximal p

/-- A Dedekind domain of characteristic zero is a Nagata ring. -/
private theorem isNagataRing_of_isDedekindDomain_of_charZero (R : Type u) [CommRing R]
    [IsDedekindDomain R] [CharZero R] : IsNagataRing R := by
  refine ⟨inferInstance, fun p hp ↦ ?_⟩
  rcases eq_or_ne p ⊥ with rfl | hp0
  · exact IsJapaneseRing.of_ringEquiv (RingEquiv.quotientBot R).symm
      (isJapaneseRing_of_isIntegrallyClosed R)
  · have := Ideal.isMaximal_of_isPrime_of_ne_bot p hp0
    exact isJapaneseRing_quotient_of_isMaximal p

/-- Fields, the ring `ℤ` and Dedekind domains of characteristic zero are Nagata rings. -/
@[stacks 0335 "(1), (3) and (4)"]
theorem _root_.isNagataRing_field_and_int_and_isDedekindDomain :
    (∀ (K : Type u) [Field K], IsNagataRing K) ∧
    IsNagataRing ℤ ∧
    ∀ (R : Type u) [CommRing R] [IsDedekindDomain R] [CharZero R], IsNagataRing R :=
  ⟨fun K _ ↦ isNagataRing_of_forall_isPrime_isMaximal K fun _ hp ↦ hp.isMaximal',
   isNagataRing_of_isDedekindDomain_of_charZero ℤ,
   fun R _ _ _ ↦ isNagataRing_of_isDedekindDomain_of_charZero R⟩

end DCAG.Nagata.FieldAndDedekindDomain

/-- A field is a Nagata ring. -/
@[stacks 0335 "(1)"]
theorem IsNagataRing.of_field {K : Type u} [Field K] : IsNagataRing K :=
  isNagataRing_field_and_int_and_isDedekindDomain.{u}.1 K

add_to_stacks 0335 "(2)" IsNagataRing.of_isPrecomplete_maximalIdeal

add_to_stacks 0335 "(5)" isNagataRing_tfae
