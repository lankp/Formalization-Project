/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/NowhereDenseFibres/ComponentCount.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.CoveringFibres
public import SchemeTheory.Varieties.Defs.Fibre

/-!
# Irreducible components in fibres near the generic point

If the fibre of a morphism of finite type over the generic point of an irreducible scheme has `n`
irreducible components, then all fibres over a nonempty open subset have at least `n`.

## Main results

* `AlgebraicGeometry.exists_opens_ncard_irreducibleComponents_fiber_le`: near the generic point the
  fibres have at least as many irreducible components as the generic fibre ([Stacks, Tag 0554]).

## References

* [Stacks Project, Lemma 37.27.1 (Tag 0554)](https://stacks.math.columbia.edu/tag/0554)
-/

@[expose] public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] (η : Y)

/-- Given finitely many closed subsets `Tᵢ`, the points which lie in no `Tᵢ` with `i ≠ c` form an
open subset. -/
private theorem exists_opens_mem_iff {Z ι : Type*} [TopologicalSpace Z] [Finite ι] {T : ι → Set Z}
    (hT : ∀ i, IsClosed (T i)) (c : ι) : ∃ O : Opens Z, ∀ x, x ∈ O ↔ ∀ i, x ∈ T i → i = c := by
  refine ⟨⟨(⋃ i : {i // i ≠ c}, T i)ᶜ,
    (isClosed_iUnion_of_finite fun i : {i // i ≠ c} ↦ hT i.1).isOpen_compl⟩, fun x ↦ ?_⟩
  rw [← SetLike.mem_coe, Opens.coe_mk, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  exact ⟨fun h i hx ↦ by_contra fun hi ↦ h ⟨i, hi⟩ hx, fun h i hx ↦ i.2 (h i.1 hx)⟩

/-- Each component `C` of the generic fibre has a point which over an open neighbourhood of `η`
spreads out to points in the closure of `C` and in the closure of no other component. -/
private theorem exists_opens_subset_image_closure_diff (hη : IsGenericPoint η Set.univ)
    (C : irreducibleComponents (f.fiber η)) :
    ∃ V : Y.Opens, η ∈ V ∧ ∀ y ∈ V, ∃ x : f.fiber y,
      f.fiberι y x ∈ closure (f.fiberι η '' C.1) ∧
        ∀ D : irreducibleComponents (f.fiber η), f.fiberι y x ∈ closure (f.fiberι η '' D.1) →
          D = C := by
  have := (finite_irreducibleComponents_fiber f η).to_subtype
  obtain ⟨O, hO⟩ : ∃ O : X.Opens, ∀ x, x ∈ O ↔ ∀ D : irreducibleComponents (f.fiber η),
      x ∈ closure (f.fiberι η '' D.1) → D = C :=
    exists_opens_mem_iff (fun _ ↦ isClosed_closure) C
  let T : Closeds X := ⟨closure (f.fiberι η '' C.1), isClosed_closure⟩
  obtain ⟨c, hc⟩ := QuasiSober.sober C.2.1 (isClosed_of_mem_irreducibleComponents C.1 C.2)
  have hmem : η ∈ f '' ((T : Set X) ∩ O) := by
    refine ⟨f.fiberι η c, ⟨subset_closure ⟨c, hc.mem, rfl⟩, (hO _).2 fun D hD ↦ ?_⟩,
      f.apply_fiberι η c⟩
    have hcD : c ∈ D.1 := by
      have : c ∈ f.fiberι η ⁻¹' closure (f.fiberι η '' D.1) := hD
      rwa [← (f.fiberι η).isEmbedding.closure_eq_preimage_closure_image,
        (isClosed_of_mem_irreducibleComponents D.1 D.2).closure_eq] at this
    have hCD : C.1 ⊆ D.1 := hc.def ▸
      (isClosed_of_mem_irreducibleComponents D.1 D.2).closure_subset_iff.2
      (Set.singleton_subset_iff.2 hcD)
    exact Subtype.ext ((C.2.2 D.2.1 hCD).antisymm hCD)
  obtain ⟨V, hηV, hV⟩ := exists_opens_subset_image_inter f hη T O hmem
  refine ⟨V, hηV, fun y hy ↦ ?_⟩
  obtain ⟨x, ⟨hxC, hxO⟩, hxy⟩ := hV hy
  obtain ⟨x, rfl⟩ : x ∈ Set.range (f.fiberι y) := by rwa [f.range_fiberι]
  exact ⟨x, hxC, (hO _).1 hxO⟩

/-- **Tag 0554**: let `f : X ⟶ Y` be a morphism of finite type to an irreducible scheme with generic
point `η`. Over some open neighbourhood of `η`, the fibres of `f` have at least as many irreducible
components as the fibre over `η`. -/
@[stacks 0554, ega "IV 9.7.1" "irreducible components"]
theorem exists_opens_ncard_irreducibleComponents_fiber_le (hη : IsGenericPoint η Set.univ) :
    ∃ V : Y.Opens, η ∈ V ∧ ∀ y ∈ V,
      (irreducibleComponents (f.fiber η)).ncard ≤ (irreducibleComponents (f.fiber y)).ncard := by
  have := (finite_irreducibleComponents_fiber f η).to_subtype
  choose V hηV hV using exists_opens_subset_image_closure_diff f η hη
  obtain ⟨W, hWo, hW, hcover⟩ := exists_open_fiber_covered_by_closures f η hη
    (fun C : irreducibleComponents (f.fiber η) ↦ C.1)
    fun x ↦ ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩
  refine ⟨⟨W ∩ ⋂ C, V C, hWo.inter (isOpen_iInter_of_finite fun C ↦ (V C).2)⟩,
    ⟨hη.mem_of_isOpen_of_nonempty hWo hW, Set.mem_iInter.2 hηV⟩, fun y ⟨hyW, hyV⟩ ↦ ?_⟩
  exact card_le_ncard_irreducibleComponents_of_isClosed_cover
    (S := fun C : irreducibleComponents (f.fiber η) ↦
      f.fiberι y ⁻¹' closure (f.fiberι η '' C.1))
    (finite_irreducibleComponents_fiber f y)
    (fun C ↦ isClosed_closure.preimage (f.fiberι y).continuous)
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (hcover y hyW x))
    fun C ↦ hV C y (Set.mem_iInter.1 hyV C)

end AlgebraicGeometry
