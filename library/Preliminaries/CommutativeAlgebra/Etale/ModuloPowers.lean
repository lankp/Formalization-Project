/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/ModuloPowers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Local rings with the same residue field

## Main results

* `DCAG.Etale.PrincipalPowerIso.exists_sub_mem_maximalIdeal_of_surjective_residueFieldMap`: if a
  local homomorphism `A → B` is surjective on residue fields, then every element of `B` is congruent
  to the image of an element of `A` modulo the maximal ideal.

## References

* [Stacks Project, Tag 0GSD](https://stacks.math.columbia.edu/tag/0GSD)
* [Lindel], the Lemma on page 321.
* [KC], Lemma 4.1.5.
-/

@[expose] public section

universe u v w

open Polynomial IsLocalRing

namespace DCAG.Etale.PrincipalPowerIso

section Newton

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]

/-- Let `F : A → B` be a ring map to a local ring whose composite with `B → κ(B)` is surjective.
Then every element of `B` is congruent to the image of an element of `A` modulo the maximal
ideal. -/
theorem exists_sub_mem_maximalIdeal_of_surjective_residue_comp {A B : Type*}
    [CommRing A] [CommRing B] [IsLocalRing B] (F : A →+* B)
    (hres : Function.Surjective ((residue B).comp F)) (b : B) :
    ∃ a : A, b - F a ∈ maximalIdeal B := by
  obtain ⟨a, ha⟩ := hres (residue B b)
  exact ⟨a, Ideal.Quotient.eq.1 ha.symm⟩

/-- If a local homomorphism `A → B` is surjective on residue fields, then every element of `B` is
congruent to the image of an element of `A` modulo the maximal ideal. -/
theorem exists_sub_mem_maximalIdeal_of_surjective_residueFieldMap {A B : Type*}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (F : A →+* B) [IsLocalHom F]
    (hres : Function.Surjective (ResidueField.map F)) (b : B) :
    ∃ a : A, b - F a ∈ maximalIdeal B :=
  exists_sub_mem_maximalIdeal_of_surjective_residue_comp F
    (fun y ↦ by
      obtain ⟨x, hx⟩ := hres y
      obtain ⟨a, rfl⟩ := residue_surjective (R := A) x
      exact ⟨a, by rw [← hx, ResidueField.map_residue]; rfl⟩) b

end Newton

end DCAG.Etale.PrincipalPowerIso
