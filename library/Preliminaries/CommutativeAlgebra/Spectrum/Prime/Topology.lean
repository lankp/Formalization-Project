/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/RingTheory/Spectrum/Prime/Topology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.Tags.StacksAttribute

/-!
# Connectedness of prime spectra

## Main results

* `PrimeSpectrum.connectedSpace_iff_isIdempotentElem`: `Spec R` is connected if and only if `R` has
  no idempotents but `0` and `1`.

## References

* [Stacks Project, Tag 00EF](https://stacks.math.columbia.edu/tag/00EF)
-/

@[expose] public section

add_to_stacks 00DZ PrimeSpectrum.basicOpen
add_to_stacks 00E0 "11" PrimeSpectrum.basicOpen_eq_zeroLocus_compl
add_to_stacks 00E0 "12" PrimeSpectrum.basicOpen_eq_bot_iff
add_to_stacks 00E0 "15" PrimeSpectrum.basicOpen_mul
add_to_stacks 00E1 PrimeSpectrum.zariskiTopology
add_to_stacks 00E2 PrimeSpectrum.comap
add_to_stacks 00E2 PrimeSpectrum.comap_basicOpen
add_to_stacks 00E3 PrimeSpectrum.localization_comap_isInducing
add_to_stacks 00E4 PrimeSpectrum.localization_away_isOpenEmbedding
add_to_stacks 00E5 PrimeSpectrum.isClosedEmbedding_comap_of_surjective
add_to_stacks 00E8 PrimeSpectrum.compactSpace
add_to_stacks 00ED PrimeSpectrum.primeSpectrumProdHomeo
add_to_stacks 00ED "for an arbitrary finite product" PrimeSpectrum.sigmaToPiHomeo
add_to_stacks 04PM PrimeSpectrum.instSpectralSpace

variable {R : Type*} [CommSemiring R]

namespace PrimeSpectrum

open TopologicalSpace

attribute [local grind =] mul_zero add_zero basicOpen_zero basicOpen_one Opens.coe_bot
  Opens.coe_top Opens.coe_eq_empty in
attribute [local grind .] Set.univ_eq_empty_iff basicOpen_eq_zeroLocus_compl isClopen_compl_iff in
/-- The spectrum of a commutative semiring is preconnected if and only if `e * f = 0` and
`e + f = 1` imply `e = 0` or `f = 0`. -/
@[stacks 00EF]
theorem preconnectedSpace_iff_mul_eq_zero_add_eq_one :
    PreconnectedSpace (PrimeSpectrum R) ↔
      ∀ e f : R, e * f = 0 → e + f = 1 → e = 0 ∨ f = 0 := by
  rw [preconnectedSpace_iff_clopen]
  refine ⟨fun h e f mul add ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨he, hf⟩ := IsIdempotentElem.of_mul_add mul add
    refine (h _ (isClopen_basicOpen_of_mul_add e f mul add)).casesOn
      (fun hs ↦ Or.inl ?_) (fun hs ↦ Or.inr ?_)
    <;> exact IsIdempotentElem.eq_zero_of_isNilpotent (by assumption) <|
      basicOpen_eq_bot_iff _|>.1 <| by grind [zeroLocus_eq_basicOpen_of_mul_add, Set.compl_univ]
  · obtain ⟨e, f, mul, add, rfl⟩ := isClopen_iff_mul_add.1 hs
    grind

section CommRing

variable {R : Type*} [CommRing R]

/-- The spectrum of a commutative ring is preconnected if and only if the only idempotents are `0`
and `1`. -/
@[stacks 00EF]
theorem preconnectedSpace_iff_isIdempotentElem :
    PreconnectedSpace (PrimeSpectrum R) ↔ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rw [preconnectedSpace_iff_mul_eq_zero_add_eq_one]
  refine ⟨fun h e he ↦ (h e (1 - e) ?_ ?_).casesOn ?_ ?_, fun h e f mul add ↦
    (h e (IsIdempotentElem.of_mul_add mul add).1).casesOn ?_ ?_⟩
  <;> grind [isIdempotentElem_iff]

/-- The spectrum of a nonzero commutative ring is connected if and only if the only idempotents are
`0` and `1`. -/
@[stacks 00EF,
  ega "III 7.8.6.1" "special case"]
theorem connectedSpace_iff_isIdempotentElem [Nontrivial R] :
    ConnectedSpace (PrimeSpectrum R) ↔ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rw [← preconnectedSpace_iff_isIdempotentElem]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ ⟨inferInstance⟩⟩

end CommRing

end PrimeSpectrum
