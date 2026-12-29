/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/DirectSum/ProjectiveCountablyGenerated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.DirectSum.CountablyGenerated

/-!
# Projective modules as direct sums of countably generated modules

## Main results

* `Submodule.exists_sSupIndep_countable_span_projective_of_projective`: a projective module is a
  direct sum of countably generated projective modules.

## References

* [Stacks Project, Tag 058Y](https://stacks.math.columbia.edu/tag/058Y)
* I. Kaplansky, *Projective modules*, Ann. of Math. (2) 68 (1958), 372-377
-/

@[expose] public section

namespace DCAG.DirectSum.ProjectiveDecomposition

open Submodule

/-! ### Lattice preliminaries -/

/-- An order isomorphism carries an independent set of lattice elements to an independent set. -/
private lemma sSupIndep_image_orderIso {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (e : α ≃o β) {s : Set α} (hs : sSupIndep s) : sSupIndep (e '' s) := by
  simpa [Set.range_comp] using (((sSupIndep_iff s).1 hs).map_orderIso e).sSupIndep_range

/-- A member of an independent set of lattice elements with supremum `⊤` is complemented by the
supremum of the other members. -/
private lemma isCompl_sSup_sdiff_singleton {α : Type*} [CompleteLattice α] {S : Set α} {a : α}
    (hS : sSupIndep S) (htop : sSup S = ⊤) (ha : a ∈ S) : IsCompl a (sSup (S \ {a})) :=
  ⟨hS ha, codisjoint_iff.2 <| by
    rw [← sSup_insert, Set.insert_sdiff_singleton, Set.insert_eq_self.2 ha, htop]⟩

/-! ### Direct sums of countably generated submodules -/

/-- Being an internal direct sum of countably generated submodules — an independent set of
submodules with supremum `⊤`, each spanned by a countable set — is transported along a linear
equivalence. -/
private lemma exists_sSupIndep_countable_span_of_linearEquiv {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N)
    (h : ∃ S : Set (Submodule R M), sSupIndep S ∧ sSup S = ⊤ ∧
      ∀ K ∈ S, ∃ t : Set M, t.Countable ∧ span R t = K) :
    ∃ S : Set (Submodule R N), sSupIndep S ∧ sSup S = ⊤ ∧
      ∀ K ∈ S, ∃ t : Set N, t.Countable ∧ span R t = K := by
  obtain ⟨S, hindep, htop, hcnt⟩ := h
  refine ⟨orderIsoMapComap e '' S, sSupIndep_image_orderIso _ hindep, ?_, ?_⟩
  · rw [sSup_image, ← (orderIsoMapComap e).map_sSup, htop, (orderIsoMapComap e).map_top]
  · rintro K ⟨K₀, hK₀, rfl⟩
    obtain ⟨t, ht, hspan⟩ := hcnt K₀ hK₀
    exact ⟨e '' t, ht.image _, by rw [← hspan]; exact (map_span (e : M →ₗ[R] N) t).symm⟩

/-- A free module is the internal direct sum of the singly generated submodules spanned by the
members of a basis; in particular it is a direct sum of countably generated submodules. -/
private lemma exists_sSupIndep_countable_span_of_free {R F : Type*} [Semiring R] [AddCommMonoid F]
    [Module R F] [Module.Free R F] :
    ∃ S : Set (Submodule R F), sSupIndep S ∧ sSup S = ⊤ ∧
      ∀ N ∈ S, ∃ t : Set F, t.Countable ∧ span R t = N := by
  let b := Module.Free.chooseBasis R F
  refine ⟨Set.range fun i => span R {b i},
    b.linearIndependent.iSupIndep_span_singleton.sSupIndep_range, ?_, ?_⟩
  · rw [sSup_range, ← span_iUnion, Set.iUnion_singleton_eq_range, b.span_eq]
  · rintro N ⟨i, rfl⟩
    exact ⟨{b i}, Set.countable_singleton _, rfl⟩

/-- A retract of a module which is an internal direct sum of countably generated submodules is
again one: the retract form of Stacks 058X. If `F` is a direct sum of countably generated
submodules and `p ∘ₗ i = LinearMap.id` for `i : M →ₗ[R] F` and `p : F →ₗ[R] M`, then `M` is a
direct sum of countably generated submodules.

The map `F → LinearMap.range i` induced by `p` restricts to the identity on `LinearMap.range i`,
so that range is complemented in `F` by the kernel of that projection and Stacks 058X makes it a
direct sum of countably generated submodules; `i` is injective, so `M` is isomorphic to it and
inherits the decomposition. -/
private lemma exists_sSupIndep_countable_span_of_split {R F M : Type*} [Ring R] [AddCommGroup F]
    [Module R F] [AddCommGroup M] [Module R M]
    (hF : ∃ S : Set (Submodule R F), sSupIndep S ∧ sSup S = ⊤ ∧
      ∀ N ∈ S, ∃ t : Set F, t.Countable ∧ span R t = N)
    (i : M →ₗ[R] F) (p : F →ₗ[R] M) (h : p ∘ₗ i = LinearMap.id) :
    ∃ S : Set (Submodule R M), sSupIndep S ∧ sSup S = ⊤ ∧
      ∀ N ∈ S, ∃ t : Set M, t.Countable ∧ span R t = N := by
  have hpi : ∀ m, p (i m) = m := fun m => congrArg (fun g : M →ₗ[R] M => g m) h
  have hinj : Function.Injective i := Function.LeftInverse.injective hpi
  have hproj : ∀ x : ↥(LinearMap.range i),
      ((LinearEquiv.ofInjective i hinj).toLinearMap ∘ₗ p) ↑x = x := by
    rintro ⟨x, m, rfl⟩
    exact Subtype.ext (by simp [hpi])
  exact exists_sSupIndep_countable_span_of_linearEquiv (LinearEquiv.ofInjective i hinj).symm
    (exists_sSupIndep_countable_span_of_isCompl hF _ _ (LinearMap.isCompl_of_proj hproj))

/-- A complemented submodule of a projective module is projective: the `IsCompl` form of
`Module.Projective.of_split`. -/
private lemma projective_of_isCompl {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Module.Projective R M] {N Q : Submodule R M} (h : IsCompl N Q) : Module.Projective R ↥N :=
  Module.Projective.of_split N.subtype (N.projectionOnto Q h) (projectionOnto_comp_subtype h)

/-! ### Kaplansky's theorem -/

/-- Let `M` be a projective module over a ring `R`. Then `M` is a direct sum of countably generated
projective `R`-modules: there is an independent set of submodules of `M` with supremum `⊤`, each
spanned by a countable set and each projective over `R`. -/
@[stacks 058Y "Being a direct sum of countably generated projective modules is written internally,
  as in 058W and 058X: an independent set of submodules with supremum `⊤`, each spanned by a
  countable set and each projective. Countable generation is a countable spanning set."]
public theorem _root_.Submodule.exists_sSupIndep_countable_span_projective_of_projective {R : Type*}
    {M : Type*}
    [Ring R] [AddCommGroup M] [Module R M] [Module.Projective R M] :
    ∃ S : Set (Submodule R M), sSupIndep S ∧ sSup S = ⊤ ∧
      ∀ N ∈ S, (∃ t : Set M, t.Countable ∧ span R t = N) ∧ Module.Projective R ↥N := by
  -- `M` is a retract of the free module `M →₀ R`, by a section `σ` of the canonical map.
  obtain ⟨σ, hσ⟩ := Module.projective_def'.1 ‹Module.Projective R M›
  obtain ⟨S, hindep, htop, hcnt⟩ := exists_sSupIndep_countable_span_of_split
    exists_sSupIndep_countable_span_of_free σ (Finsupp.linearCombination R id) hσ
  -- Each summand is a direct summand of `M`, hence projective.
  exact ⟨S, hindep, htop, fun N hN =>
    ⟨hcnt N hN, projective_of_isCompl (isCompl_sSup_sdiff_singleton hindep htop hN)⟩⟩

end DCAG.DirectSum.ProjectiveDecomposition

@[expose] public section

namespace Submodule

end Submodule

end
