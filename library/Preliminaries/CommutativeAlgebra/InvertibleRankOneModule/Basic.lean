/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleRankOneModule/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Preliminaries.MoreOnAlgebra.Projective.Invertible

import Preliminaries.CommutativeAlgebra.Norm.Projective

/-!
# An invertible module is exactly a finite locally free module of rank one

Let `R` be a commutative ring and `M` an `R`-module. This file proves

`Module.IsFiniteLocallyFreeOfRank R M 1 ↔ Module.Invertible R M`,

that is, `M` is invertible exactly when there is a family of elements of `R` generating the unit
ideal such that each localization of `M` away from one of them has a basis indexed by `Fin 1`.

## Main results

* `Module.invertible_of_isFiniteLocallyFreeOfRank_one`: finite locally free of rank one implies
  invertible.
* `Module.isFiniteLocallyFreeOfRank_one_of_invertible`: invertible implies finite locally free of
  rank one.

## Implementation notes

Mathlib's `Module.Invertible.exists_finset_free_localization` gives localizations of an invertible
module that are free; `Module.Invertible.free_iff_linearEquiv` gives their rank. Conversely a finite
locally free module is finite and projective (`Module.finite_projective_tfae`), and it is invertible
if moreover its rank is one everywhere
(`Module.finite_projective_rankAtStalk_one_tfae_invertible_exists_tensor_inverse`).

## References

* [Stacks Project, Tag 00NX](https://stacks.math.columbia.edu/tag/00NX)
* [Stacks Project, Tag 0B8I](https://stacks.math.columbia.edu/tag/0B8I)
* [Stacks Project, Tag 00NW](https://stacks.math.columbia.edu/tag/00NW)
-/

@[expose] public section

universe u

namespace Module

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

/-! ### Finiteness and flatness from a finite locally free presentation -/

/-- A finite locally free module has a set of elements generating the unit ideal, each of whose
localizations has a finite basis. -/
private theorem exists_span_eq_top_nonempty_basis_away {d : ℕ}
    (h : Module.IsFiniteLocallyFreeOfRank R M d) :
    ∃ s : Set R, Ideal.span s = ⊤ ∧
      ∀ g ∈ s, Nonempty (Basis (Fin d) (Localization.Away g) (LocalizedModule.Away g M)) := by
  obtain ⟨ι, f, hspan, hbasis⟩ := h
  refine ⟨Set.range f, by simpa using hspan, ?_⟩
  rintro g ⟨i, rfl⟩
  exact hbasis i

/-- A finite locally free module is finite: finiteness of a module is local on the base, and each
localization has a finite basis. -/
theorem finite_of_isFiniteLocallyFreeOfRank {d : ℕ}
    (h : Module.IsFiniteLocallyFreeOfRank R M d) : Module.Finite R M := by
  obtain ⟨s, hs, hbasis⟩ := exists_span_eq_top_nonempty_basis_away h
  refine Module.Finite.of_localizationSpan s hs ?_
  rintro ⟨g, hg⟩
  exact Module.Finite.of_basis (hbasis g hg).some

/-! ### The two implications -/

/-- **A finite locally free module of rank one is invertible.** It is finite and projective, and its
rank function is identically one by `Module.rankAtStalk_eq_of_isFiniteLocallyFreeOfRank`; a finite
projective module of constant rank one is invertible. -/
theorem invertible_of_isFiniteLocallyFreeOfRank_one
    (h : Module.IsFiniteLocallyFreeOfRank R M 1) : Module.Invertible R M := by
  have h6 : Module.Finite R M ∧ ∃ s : Set R, Ideal.span s = ⊤ ∧
      ∀ g ∈ s, Module.Free (Localization.Away g) (LocalizedModule.Away g M) := by
    obtain ⟨s, hs, hbasis⟩ := exists_span_eq_top_nonempty_basis_away h
    exact ⟨finite_of_isFiniteLocallyFreeOfRank h, s, hs,
      fun g hg ↦ Module.Free.of_basis (hbasis g hg).some⟩
  obtain ⟨hfin, hproj⟩ := ((Module.finite_projective_tfae R M).out 6 2).mp h6
  let : Module.Finite R M := hfin
  let : Module.Projective R M := hproj
  have hrank : Module.rankAtStalk M = Function.const (PrimeSpectrum R) 1 := by
    funext p
    exact rankAtStalk_eq_of_isFiniteLocallyFreeOfRank 1 h p
  have key := (Module.finite_projective_rankAtStalk_one_tfae_invertible_exists_tensor_inverse.{u,
    u, u} R M).1.out 1 2
  exact key.mp ⟨hfin, hproj, hrank⟩

/-- **An invertible module is finite locally free of rank one.** Mathlib's
`Module.Invertible.exists_finset_free_localization` supplies a finite family of elements
generating the unit ideal with each localization *free*; the localization of an invertible module
is invertible, and an invertible free module is isomorphic to the ring
(`Module.Invertible.free_iff_linearEquiv`), which turns each of those localizations into one with
a basis indexed by `Fin 1`. The rank is what the Mathlib lemma does not state. -/
theorem isFiniteLocallyFreeOfRank_one_of_invertible [Module.Invertible R M] :
    Module.IsFiniteLocallyFreeOfRank R M 1 := by
  obtain ⟨s, hs, hfree⟩ := Module.Invertible.exists_finset_free_localization (R := R) (M := M)
  refine ⟨{x : R // x ∈ s}, fun x ↦ (x : R), by simpa [Subtype.range_coe] using hs, fun x ↦ ?_⟩
  let : Module.Free (Localization.Away (x : R))
      (LocalizedModule (Submonoid.powers (x : R)) M) := hfree (x : R) x.2
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv
    (R := Localization.Away (x : R))
    (M := LocalizedModule (Submonoid.powers (x : R)) M) |>.mp inferInstance
  exact ⟨(Basis.singleton (Fin 1) (Localization.Away (x : R))).map e.symm⟩

end Module

end
