/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/Projective/CountablyGenerated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.DirectSum.ProjectiveCountablyGenerated
import Mathlib.LinearAlgebra.DirectSum.Basis

public import Preliminaries.CommutativeAlgebra.MittagLeffler.ShortExact
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Preliminaries.CommutativeAlgebra.MittagLeffler.ProjectiveCharacterization

/-!
# Freeness of projective modules

## Main results

* `Module.forall_free_of_projective_iff_forall_free_of_projective_of_countable_span`: every
  projective `R`-module is free if and only if every countably generated projective `R`-module is
  free.

## References

* [Stacks Project, Tag 0590](https://stacks.math.columbia.edu/tag/0590)
* I. Kaplansky, *Projective modules*, Ann. of Math. (2) 68 (1958), 372-377
-/

@[expose] public section

@[expose] public section

universe u v

namespace Module.CountableSpanFree

/-- A submodule spanned by a countable subset of the ambient module is countably generated as a
module in its own right: the preimage of the spanning set along the inclusion spans `↥N`. -/
private lemma exists_countable_span_eq_top_of_span_eq {R : Type*} {M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {N : Submodule R M} {t : Set M} (ht : t.Countable)
    (hts : Submodule.span R t = N) : ∃ s : Set ↥N, s.Countable ∧ Submodule.span R s = ⊤ := by
  subst hts
  exact ⟨_, ht.preimage Subtype.val_injective, Submodule.span_span_coe_preimage⟩

/-- A module is free as soon as it is the internal direct sum of free submodules, presented as an
independent set of submodules with supremum `⊤`: it is isomorphic to the external direct sum of the
members of that set, which is free. -/
private lemma free_of_sSupIndep_of_sSup_eq_top {R : Type*} {M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {S : Set (Submodule R M)} (hindep : sSupIndep S) (htop : sSup S = ⊤)
    (hfree : ∀ N ∈ S, Module.Free R ↥N) : Module.Free R M := by
  classical
  have : ∀ N : S, Module.Free R ↥(N : Submodule R M) := fun N => hfree N N.2
  exact Module.Free.of_equiv (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun N : S => (N : Submodule R M))
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ((sSupIndep_iff S).1 hindep)
      ((sSup_eq_iSup' S).symm.trans htop)))

/-- Let `R` be a ring. Every projective `R`-module is free if and only if every projective
`R`-module admitting a countable generating set is free. -/
public theorem forall_free_iff (R : Type u) [Ring R] :
    (∀ (M : Type v) [AddCommGroup M] [Module R M], Module.Projective R M → Module.Free R M) ↔
      ∀ (M : Type v) [AddCommGroup M] [Module R M], Module.Projective R M →
        (∃ s : Set M, s.Countable ∧ Submodule.span R s = ⊤) → Module.Free R M := by
  refine ⟨fun h M _ _ hM _ => h M hM, fun h M _ _ hM => ?_⟩
  obtain ⟨S, hindep, htop, hS⟩ :=
    Submodule.exists_sSupIndep_countable_span_projective_of_projective (R := R) (M := M)
  refine free_of_sSupIndep_of_sSup_eq_top hindep htop fun N hN => ?_
  obtain ⟨⟨t, htc, hts⟩, hproj⟩ := hS N hN
  exact h _ hproj (exists_countable_span_eq_top_of_span_eq htc hts)

end Module.CountableSpanFree

@[expose] public section

/-- Let `R` be a ring. Every projective `R`-module is free if and only if every projective
`R`-module admitting a countable generating set is free. -/
@[stacks 0590 "The equivalence, with countable generation written as a countable spanning set."]
public theorem Module.forall_free_of_projective_iff_forall_free_of_projective_of_countable_span
    (R : Type u) [Ring R] :
    (∀ (M : Type v) [AddCommGroup M] [Module R M], Module.Projective R M → Module.Free R M) ↔
      ∀ (M : Type v) [AddCommGroup M] [Module R M], Module.Projective R M →
        (∃ s : Set M, s.Countable ∧ Submodule.span R s = ⊤) → Module.Free R M :=
  Module.CountableSpanFree.forall_free_iff R

end

@[expose] public section

end

@[expose] public section

end
