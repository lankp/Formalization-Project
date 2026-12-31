/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Bases/QuasiCompactOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Spectral.Prespectral

/-!
# Coverings by quasi-compact opens

## Main definitions

* `HasCofinalCompactRefinements`: every open covering of a set is refined by a finite covering by
  quasi-compact opens with quasi-compact pairwise intersections.

## Main results

* `hasCofinalCompactRefinements_of_isCompact_isOpen`: the quasi-compact opens of a prespectral
  quasi-separated space have this property.

## References

* [Stacks Project, Tag 0069](https://stacks.math.columbia.edu/tag/0069)
-/

@[expose] public section

variable {X : Type*} [TopologicalSpace X]

/-- Every open covering `V` of `U` is refined by a finite covering of `U` by quasi-compact opens
with quasi-compact pairwise intersections. -/
def HasCofinalCompactRefinements (U : Set X) : Prop :=
  ∀ {K : Type*} (V : K → Set X), (∀ k, IsOpen (V k)) → U ⊆ ⋃ k, V k →
    ∃ (ι : Type) (J : Finset ι) (W : ι → Set X),
      (∀ j ∈ J, IsOpen (W j)) ∧
      (∀ j ∈ J, IsCompact (W j)) ∧
      U = ⋃ j ∈ J, W j ∧
      (∀ j ∈ J, ∀ j' ∈ J, IsCompact (W j ∩ W j')) ∧
      (∀ j ∈ J, ∃ k, W j ⊆ V k)

/-- In a prespectral quasi-separated space every open covering of a quasi-compact open `U` is
refined by a finite covering of `U` by quasi-compact opens with quasi-compact pairwise
intersections. -/
theorem hasCofinalCompactRefinements_of_isCompact_isOpen
    (h1 : PrespectralSpace X) (h2 : QuasiSeparatedSpace X)
    {U : Set X} (hUopen : IsOpen U) (hUcomp : IsCompact U) :
    HasCofinalCompactRefinements U := by
  intro K V hV hUV
  have h (x : U) : ∃ b, (IsOpen b ∧ IsCompact b) ∧ x.1 ∈ b ∧ b ⊆ U ∧ ∃ k, b ⊆ V k := by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hUV x.2)
    obtain ⟨b, hb, hxb, hbV⟩ :=
      h1.isTopologicalBasis.exists_subset_of_mem_open
        (Set.mem_inter hk x.2) ((hV k).inter hUopen)
    exact ⟨b, hb, hxb, hbV.trans Set.inter_subset_right, k, hbV.trans Set.inter_subset_left⟩
  choose b hb hxb hbU hbV using h
  obtain ⟨F, hF⟩ := hUcomp.elim_finite_subcover b (fun x ↦ (hb x).1)
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxb _⟩
  let e := F.equivFin.symm
  refine ⟨Fin F.card, Finset.univ, fun i ↦ b (e i), fun i _ ↦ (hb _).1, fun i _ ↦ (hb _).2,
    Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun i _ ↦ hbU _),
    fun i _ j _ ↦ h2.inter_isCompact _ _ (hb _).1 (hb _).2 (hb _).1 (hb _).2, fun i _ ↦ hbV _⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hF hx)
  exact Set.mem_iUnion₂.mpr ⟨e.symm ⟨y, hy⟩, Finset.mem_univ _, by simpa using hxy⟩
