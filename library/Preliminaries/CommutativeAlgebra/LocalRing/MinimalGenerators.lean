/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalRing/MinimalGenerators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.SpanRankOperations
public import Preliminaries.CommutativeAlgebra.Sequence.Regular.Basic

/-!
# Minimal generators of the maximal ideal in a given set of generators

## Main results

* `IsLocalRing.exists_fn_mem_ofList_eq_maximalIdeal_of_span_eq`: a set that generates the maximal
  ideal `𝔪` of a Noetherian local ring contains a family of `𝔪.spanFinrank` generators.
* `Ideal.spanFinrank_le_add_spanFinrank_map_quotientMk`: subadditivity of the least number of
  generators.
-/

@[expose] public section

open IsLocalRing

universe u

/-- For ideals `I ≤ p` of a Noetherian ring the least number of generators of `p` is at most the sum
of those of `I` and of `p / I`. -/
theorem Ideal.spanFinrank_le_add_spanFinrank_map_quotientMk
    {R : Type*} [CommRing R] [IsNoetherianRing R] {I p : Ideal R} (h : I ≤ p) :
    p.spanFinrank ≤ I.spanFinrank + (Ideal.map (Ideal.Quotient.mk I) p).spanFinrank := by
  obtain ⟨s, hs, hsI⟩ := (IsNoetherian.noetherian I).exists_span_set_encard_eq_spanFinrank
  obtain ⟨t, ht, htp⟩ := (IsNoetherian.noetherian
    (p.map (Ideal.Quotient.mk I))).exists_span_set_encard_eq_spanFinrank
  obtain ⟨t', -, ht'⟩ := Set.SurjOn.exists_bijOn_subset (f := Ideal.Quotient.mk I) (t := t)
    fun y _ ↦ (Set.mem_image _ Set.univ y).mpr (by simpa using Ideal.Quotient.mk_surjective y)
  have hp : Ideal.span (s ∪ t') = p := by
    rw [Ideal.span_union, ← Ideal.comap_map_mk h, ← htp, ← ht'.image_eq]
    change _ = Ideal.comap _ (Ideal.span _)
    rw [← Ideal.map_span, Ideal.comap_map_quotientMk]
    exact congrArg (· ⊔ _) hsI
  have hle := (Submodule.spanFinrank_span_le_encard (R := R) (s ∪ t')).trans
    (Set.encard_union_le s t')
  rw [hs, ← ht'.injOn.encard_image, ht'.image_eq, ht] at hle
  rw [← Ideal.span, hp] at hle
  exact_mod_cast hle

namespace IsLocalRing

variable {B : Type u} [CommRing B] [IsLocalRing B]

/-- A family in `𝔪` has cotangent images spanning `𝔪/𝔪²` if and only if it generates `𝔪` as an
ideal. -/
private theorem span_range_toCotangent_eq_top_iff [IsNoetherianRing B] {ι : Type*}
    (v : ι → ↥(maximalIdeal B)) :
    Submodule.span (ResidueField B) (Set.range ((maximalIdeal B).toCotangent ∘ v)) = ⊤ ↔
      Ideal.span (Set.range fun i ↦ (v i : B)) = maximalIdeal B := by
  rw [Set.range_comp, CotangentSpace.span_image_eq_top_iff,
    ← (Submodule.map_injective_of_injective
      (Submodule.injective_subtype (maximalIdeal B))).eq_iff, Submodule.map_span,
    Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
  rfl

/-- The extraction of `IsLocalRing.exists_fn_mem_ofList_eq_maximalIdeal_of_span_eq`, with the
length of the family existentially bound rather than written as `(𝔪_B).spanFinrank`. -/
private theorem exists_fn_mem_span_range_eq_maximalIdeal_aux [IsNoetherianRing B] {s : Set B}
    (hs : Ideal.span s = maximalIdeal B) :
    ∃ (n : ℕ) (y : Fin n → B), n = (maximalIdeal B).spanFinrank ∧ (∀ i, y i ∈ s) ∧
      Ideal.span (Set.range y) = maximalIdeal B := by
  -- the images of `s` span the cotangent space; a linearly independent subfamily is a basis
  let v (x : s) : ↥(maximalIdeal B) := ⟨x, hs ▸ Ideal.subset_span x.2⟩
  have hvspan : Submodule.span (ResidueField B) (Set.range ((maximalIdeal B).toCotangent ∘ v)) =
      ⊤ := (span_range_toCotangent_eq_top_iff v).mpr (by simpa [v] using hs)
  obtain ⟨κ, a, -, haspan, hali⟩ := exists_linearIndependent' (K := ResidueField B)
    (V := CotangentSpace B) ((maximalIdeal B).toCotangent ∘ v)
  have := hali.finite_of_isNoetherian
  have := Fintype.ofFinite κ
  have hcard : Module.finrank (ResidueField B) (CotangentSpace B) = Fintype.card κ :=
    Module.finrank_eq_card_basis (Module.Basis.mk hali (by rw [haspan, hvspan]))
  refine ⟨Fintype.card κ, fun i ↦ v (a ((Fintype.equivFin κ).symm i)), ?_,
    fun i ↦ (a _).2, ?_⟩
  · rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hcard]
  · refine (span_range_toCotangent_eq_top_iff (v ∘ a ∘ (Fintype.equivFin κ).symm)).mp ?_
    rw [← Function.comp_assoc, ← Function.comp_assoc,
      (Fintype.equivFin κ).symm.surjective.range_comp, haspan, hvspan]

/-- If a set `s` generates the maximal ideal `𝔪` of a Noetherian local ring, then `𝔪` is generated
by `𝔪.spanFinrank` elements of `s`. -/
theorem exists_fn_mem_ofList_eq_maximalIdeal_of_span_eq [IsNoetherianRing B] {s : Set B}
    (hs : Ideal.span s = maximalIdeal B) :
    ∃ y : Fin (maximalIdeal B).spanFinrank → B, (∀ i, y i ∈ s) ∧
      Ideal.ofList (List.ofFn y) = maximalIdeal B := by
  obtain ⟨n, y, hn, hys, hyspan⟩ := exists_fn_mem_span_range_eq_maximalIdeal_aux hs
  subst hn
  exact ⟨y, hys, (Ideal.ofList_ofFn y).trans hyspan⟩

end IsLocalRing
