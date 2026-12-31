/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/UniversallyInjectiveUnramified/ClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.UniversallyInjectiveUnramified.Basic

/-!
# Characterizations of closed immersions of schemes

A morphism of schemes is a closed immersion exactly when it is a proper monomorphism. The latter
condition is in turn equivalent to five characterizations using unramifiedness, universal
closedness, universal injectivity, local finite type and formal unramifiedness.

## Main results

* `AlgebraicGeometry.closedImmersion_conditions_tfae`: the six equivalent characterizations of a
  proper monomorphism.

## References

* [Stacks Project, Tag 04XV](https://stacks.math.columbia.edu/tag/04XV)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

private theorem properMono_iff_universallyClosed_unramifiedMono
    {X S : Scheme.{u}} (f : X ⟶ S) :
    IsProper f ∧ Mono f ↔
      UniversallyClosed f ∧ (Unramified f ∧ Mono f) := by
  have h := universallyInjective_unramified_tfae f
  have h31 := h.out 3 1
  constructor
  · rintro ⟨hp, hm⟩
    have : IsProper f := hp
    exact ⟨inferInstance, h31.mp ⟨inferInstance, hm⟩⟩
  · rintro ⟨huc, hram⟩
    have : Mono f := hram.2
    have : UniversallyClosed f := huc
    have : LocallyOfFiniteType f := (h31.mpr hram).1
    exact ⟨⟨⟩, hram.2⟩

/-- The six equivalent characterizations of a proper monomorphism. -/
@[stacks 04XV "(2) <=> (3) <=> (4) <=> (5) <=> (6) <=> (7)",
  ega "IV 18.12.6" "b) <=> c)",
  ega "IV 8.11.5" "b) <=> c)"]
theorem closedImmersion_conditions_tfae {X S : Scheme.{u}} (f : X ⟶ S) :
    List.TFAE
      [ IsProper f ∧ Mono f,
        IsProper f ∧ (Unramified f ∧ UniversallyInjective f),
        UniversallyClosed f ∧ (Unramified f ∧ Mono f),
        UniversallyClosed f ∧ (Unramified f ∧ UniversallyInjective f),
        UniversallyClosed f ∧ (LocallyOfFiniteType f ∧ Mono f),
        UniversallyClosed f ∧
          (UniversallyInjective f ∧ (LocallyOfFiniteType f ∧ FormallyUnramified f)) ] := by
  refine List.tfae_of_forall (b := UniversallyClosed f ∧ (Unramified f ∧ Mono f)) fun p hp ↦ ?_
  have h := universallyInjective_unramified_tfae f
  have h21 := h.out 2 1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact properMono_iff_universallyClosed_unramifiedMono f
  · constructor
    · rintro ⟨hp, hr, hi⟩
      exact (properMono_iff_universallyClosed_unramifiedMono f).mp ⟨hp, (h21.mp ⟨hr, hi⟩).2⟩
    · intro h
      have hp := (properMono_iff_universallyClosed_unramifiedMono f).mpr h
      have : Mono f := hp.2
      exact ⟨hp.1, h.2.1, inferInstance⟩
  · exact Iff.rfl
  · exact and_congr Iff.rfl h21
  · exact and_congr Iff.rfl (h.out 3 1)
  · exact and_congr Iff.rfl (h.out 4 1)

end AlgebraicGeometry
