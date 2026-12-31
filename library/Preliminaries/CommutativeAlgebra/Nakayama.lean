/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/RingTheory/Nakayama.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Nakayama
public import Preliminaries.Tags.StacksAttribute

/-!
# Further forms of Nakayama's lemma

Mathlib has parts (1)–(4), (6) and (8) of Stacks 00DV. Here are part (5), a map that is surjective
modulo `I` is surjective after inverting some `r ∈ 1 + I`; part (7), the same for generators; and
parts (9)–(12), the forms for a nilpotent ideal, which need no finiteness.

## References

* [Stacks Project, Tag 00DV](https://stacks.math.columbia.edu/tag/00DV)
-/

@[expose] public section

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

add_to_stacks 00DV "(6)"
  LinearMap.surjective_of_surjective_comp_mkQ

/-- If `N → M ⧸ I • ⊤` is surjective then `⊤ ≤ range φ ⊔ I • ⊤`. -/
private theorem top_le_range_sup_smul_top_of_surjective_comp_mkQ
    (I : Ideal R) (φ : N →ₗ[R] M)
    (hsurj : Function.Surjective ((I • (⊤ : Submodule R M)).mkQ ∘ₗ φ)) :
    (⊤ : Submodule R M) ≤ LinearMap.range φ ⊔ I • ⊤ := by
  rw [top_le_iff, sup_comm, ← Submodule.map_mkQ_eq_top, ← LinearMap.range_comp]
  exact LinearMap.range_eq_top_of_surjective _ hsurj

/-- If `s` spans `M ⧸ I • ⊤` then `span R s ⊔ I • ⊤ = ⊤`. -/
private theorem span_sup_smul_top_eq_top_of_span_image_mk_eq_top
    (I : Ideal R) (s : Set M)
    (hs : Submodule.span R
      (Submodule.Quotient.mk '' s : Set (M ⧸ I • (⊤ : Submodule R M))) = ⊤) :
    Submodule.span R s ⊔ I • ⊤ = ⊤ := by
  rwa [sup_comm, ← Submodule.map_mkQ_eq_top, Submodule.map_span]

/-- If `N ≤ I • N` and `I` is nilpotent, then `N = ⊥`. -/
@[stacks 00DV "(9)"]
theorem Submodule.eq_bot_of_le_smul_of_isNilpotent (I : Ideal R) (N : Submodule R M)
    (hI : IsNilpotent I) (hN : N ≤ I • N) : N = ⊥ := by
  obtain ⟨n, hn⟩ := hI
  simpa using (hn ▸ le_pow_smul hN n : _ ≤ (0 : Ideal R) • N)

open Submodule in
/-- If `N' ≤ N ⊔ I • N'` and `I` is nilpotent, then `N' ≤ N`. -/
@[stacks 00DV "(10)"]
theorem Submodule.le_of_le_smul_of_isNilpotent {I : Ideal R} {N N' : Submodule R M}
    (hI : IsNilpotent I) (hNN : N' ≤ N ⊔ I • N') : N' ≤ N := by
  rw [← Submodule.ker_mkQ N, LinearMap.le_ker_iff_map]
  refine Submodule.eq_bot_of_le_smul_of_isNilpotent I _ hI ?_
  grw [map_mono hNN, Submodule.map_sup, mkQ_map_self, bot_sup_eq, map_smul'']

open Submodule in
/-- If `φ : N →ₗ[R] M` has `N/IN → M/IM` surjective and `I` is nilpotent, then `φ` is surjective. -/
@[stacks 00DV "(11)"]
theorem LinearMap.surjective_of_surjective_comp_mkQ_of_isNilpotent
    (I : Ideal R) (φ : N →ₗ[R] M) (hI : IsNilpotent I)
    (hsurj : Function.Surjective ((I • (⊤ : Submodule R M)).mkQ ∘ₗ φ)) :
    Function.Surjective φ :=
  φ.range_eq_top.1 <| eq_top_iff.2 <| le_of_le_smul_of_isNilpotent hI <|
    top_le_range_sup_smul_top_of_surjective_comp_mkQ I φ hsurj

open Submodule in
/-- If `s` generates `M/IM` and `I` is nilpotent, then `s` generates `M`. -/
@[stacks 00DV "(12)"]
theorem Submodule.span_eq_top_of_span_image_mkQ_eq_top_of_isNilpotent
    (I : Ideal R) (hI : IsNilpotent I) (s : Set M)
    (hs : Submodule.span R
      (Submodule.Quotient.mk '' s : Set (M ⧸ I • (⊤ : Submodule R M))) = ⊤) :
    Submodule.span R s = ⊤ :=
  eq_top_iff.2 <| le_of_le_smul_of_isNilpotent hI
    (span_sup_smul_top_eq_top_of_span_image_mk_eq_top I s hs).ge
