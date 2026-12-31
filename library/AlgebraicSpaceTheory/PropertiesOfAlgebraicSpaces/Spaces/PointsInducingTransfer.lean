/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsInducingTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange

/-!
# Morphisms inducing the topology on points, and base change

Let `Z ⟶ X` be a morphism of presheaves on the big fppf site and `W = Z ×_X P` its base change along
a morphism `P ⟶ X` that is open on points. If `W ⟶ P` induces the topology of `|W|` and `|W| ⟶ |Z|`
is surjective, then `Z ⟶ X` induces the topology of `|Z|`. The topology on points is the one for
which étale charts are continuous and open on points
(`AlgebraicGeometry.Space.existsUnique_pointTopologyFamily`).

## Main results

* `AlgebraicGeometry.Space.isInducing_pointsMap_of_exists_points`: the statement for a commutative
  square with a lifting property.
* `AlgebraicGeometry.Space.isInducing_pointsMap_of_isPullback`: the statement for a cartesian
  square.
* `AlgebraicGeometry.Space.exists_isOpen_inter_eq_singleton`: a nonempty finite subset of a `T0`
  space has a point that is open in it.

## References

* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Tag 0ABJ](https://stacks.math.columbia.edu/tag/0ABJ)
* [Stacks Project, Tag 0AC8](https://stacks.math.columbia.edu/tag/0AC8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-! ### Isolating a point of a finite subset of a T0 space -/

/-- A nonempty finite subset `F` of a `T0` space contains a point `v` with an open neighbourhood
that contains no other point of `F`. -/
theorem exists_isOpen_inter_eq_singleton {α : Type*} [TopologicalSpace α] [T0Space α]
    {F : Set α} (hfin : Set.Finite F) (hne : F.Nonempty) :
    ∃ v ∈ F, ∃ O : Set α, IsOpen O ∧ v ∈ O ∧ O ∩ F = {v} := by
  obtain ⟨v, hvF, hmax⟩ := Set.Finite.exists_maximalFor (fun x : α ↦ closure {x}) F hfin hne
  have hkey : ∀ v' ∈ F, v ∈ closure {v'} → v' = v := by
    intro v' hv' hmem
    have h1 : closure {v} ⊆ closure {v'} :=
      closure_minimal (by simpa using hmem) isClosed_closure
    have h2 : closure {v'} ⊆ closure {v} := hmax hv' h1
    exact ((specializes_iff_closure_subset.mpr h2).antisymm
      (specializes_iff_closure_subset.mpr h1)).eq.symm
  have hvC : v ∉ ⋃ v' ∈ F \ {v}, closure {v'} := by
    intro hmem
    obtain ⟨v', hv', hmemc⟩ := Set.mem_iUnion₂.mp hmem
    exact hv'.2 (hkey v' hv'.1 hmemc)
  refine ⟨v, hvF, (⋃ v' ∈ F \ {v}, closure {v'})ᶜ, ?_, hvC, ?_⟩
  · exact ((hfin.sdiff).isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl
  · refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hvC, hvF⟩, fun x hx ↦ ?_⟩
    by_contra hne'
    exact hx.1 (Set.mem_iUnion₂.mpr ⟨x, ⟨hx.2, hne'⟩, subset_closure rfl⟩)

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The transfer -/

attribute [local instance] pointTopology

/-- Let ``` W ⟶ P ↓ ↓ Z ⟶ X ``` be a commutative square with `|P| ⟶ |X|` open, `|W| ⟶ |P|` inducing
and `|W| ⟶ |Z|` surjective, such that any two points of `|Z|` and `|P|` with the same image in `|X|`
come from one point of `|W|`. Then `|Z| ⟶ |X|` is inducing. -/
theorem isInducing_pointsMap_of_exists_points
    {W P Z X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {α : W ⟶ Z} {β : W ⟶ P} {π : Z ⟶ X} {ρ : P ⟶ X} (hcomm : α ≫ π = β ≫ ρ)
    (hρ : IsOpenMap (pointsMap B S hS P ρ))
    (hβ : Topology.IsInducing (pointsMap B S hS W β))
    (hα : Function.Surjective (pointsMap B S hS W α))
    (hlift : ∀ (z : points B S hS Z) (o : points B S hS P),
      pointsMap B S hS Z π z = pointsMap B S hS P ρ o →
      ∃ w : points B S hS W, pointsMap B S hS W α w = z ∧
        pointsMap B S hS W β w = o) :
    Topology.IsInducing (pointsMap B S hS Z π) := by
  have key : ∀ T : Set (points B S hS Z), IsOpen T →
      ∃ V : Set (points B S hS X), IsOpen V ∧ pointsMap B S hS Z π ⁻¹' V = T := by
    intro T hT
    obtain ⟨O, hO, hOeq⟩ := hβ.isOpen_iff.mp
      (hT.preimage (continuous_pointsMap B S hS α))
    have hiff : ∀ w, pointsMap B S hS W β w ∈ O ↔ pointsMap B S hS W α w ∈ T :=
      fun w ↦ Set.ext_iff.mp hOeq w
    refine ⟨pointsMap B S hS P ρ '' O, hρ O hO, ?_⟩
    apply Set.eq_of_subset_of_subset
    · rintro z ⟨o, hoO, hoz⟩
      obtain ⟨w, hwα, hwβ⟩ := hlift z o hoz.symm
      rwa [← hwα, ← hiff, hwβ]
    · intro z hz
      obtain ⟨w, hwα⟩ := hα z
      refine ⟨_, (hiff w).mpr (by rwa [hwα]), ?_⟩
      rw [← hwα, ← pointsMap_apply_comm B S hS hcomm w]
  exact (Topology.isInducing_iff _).mpr (le_antisymm
    (continuous_iff_le_induced.mp (continuous_pointsMap B S hS π))
    (TopologicalSpace.le_def.mpr fun T hT ↦ isOpen_induced_iff.mpr (key T hT)))

/-- Let `W = Z ×_X P` be a cartesian square with `|P| ⟶ |X|` open, `|W| ⟶ |P|` inducing and `|W| ⟶
|Z|` surjective. Then `|Z| ⟶ |X|` is inducing. -/
theorem isInducing_pointsMap_of_isPullback
    {W P Z X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {α : W ⟶ Z} {β : W ⟶ P} {π : Z ⟶ X} {ρ : P ⟶ X} (hsq : IsPullback α β π ρ)
    (hρ : IsOpenMap (pointsMap B S hS P ρ))
    (hβ : Topology.IsInducing (pointsMap B S hS W β))
    (hα : Function.Surjective (pointsMap B S hS W α)) :
    Topology.IsInducing (pointsMap B S hS Z π) :=
  isInducing_pointsMap_of_exists_points B S hS hsq.w hρ hβ hα
    fun z o hzo ↦ exists_points_of_isPullback B S hS hsq z o hzo

end AlgebraicGeometry.Space
