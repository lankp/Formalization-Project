/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/DimensionFunctionObstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary

/-!
# Dimension functions on open subspaces

## Main definitions

* `TopologicalSpace.DimensionFunction.comp`: the pullback of a dimension function along an open
  embedding.

## Main results

* `TopologicalSpace.IsImmediateSpecialization.map_of_isOpenEmbedding`: an open embedding preserves
  immediate specializations.
-/

@[expose] public section

namespace TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- An open embedding carries an immediate specialization to an immediate one. -/
theorem IsImmediateSpecialization.map_of_isOpenEmbedding {Y : Type*} [TopologicalSpace Y]
    {f : Y → X} (hf : Topology.IsOpenEmbedding f) {y₁ y₂ : Y}
    (h : IsImmediateSpecialization y₁ y₂) : IsImmediateSpecialization (f y₁) (f y₂) := by
  obtain ⟨hspec, hne, hmid⟩ := h
  refine ⟨hf.isInducing.specializes_iff.mpr hspec, fun he ↦ hne (hf.injective he), ?_⟩
  intro z hz₁ hz₂
  obtain ⟨y₃, rfl⟩ : z ∈ Set.range f :=
    hz₂.mem_open hf.isOpen_range (Set.mem_range_self _)
  rcases hmid y₃ (hf.isInducing.specializes_iff.mp hz₁)
    (hf.isInducing.specializes_iff.mp hz₂) with h | h
  · exact Or.inl (congrArg f h)
  · exact Or.inr (congrArg f h)

/-- An immediate specialization whose special point lies in an open `V` is an immediate
specialization of `V`. -/
theorem IsImmediateSpecialization.subtype_of_isOpen {V : Set X} (hV : IsOpen V) {x y : X}
    (h : IsImmediateSpecialization x y) (hy : y ∈ V) :
    IsImmediateSpecialization (⟨x, h.1.mem_open hV hy⟩ : V) ⟨y, hy⟩ := by
  obtain ⟨hspec, hne, hmid⟩ := h
  refine ⟨Topology.IsInducing.subtypeVal.specializes_iff.mp hspec,
    fun he ↦ hne (congrArg Subtype.val he), ?_⟩
  intro z hz₁ hz₂
  rcases hmid z.1 (Topology.IsInducing.subtypeVal.specializes_iff.mpr hz₁)
    (Topology.IsInducing.subtypeVal.specializes_iff.mpr hz₂) with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- The pullback of a dimension function along an open embedding. -/
def DimensionFunction.comp {Y : Type*} [TopologicalSpace Y] {f : Y → X}
    (hf : Topology.IsOpenEmbedding f) (d : DimensionFunction X) : DimensionFunction Y where
  toFun := d ∘ f
  strictAnti_specializes := by
    intro _ _ h hne
    exact d.strictAnti_specializes (hf.isInducing.specializes_iff.mpr h) fun he ↦
      hne (hf.injective he)
  step_immediate := by
    intro _ _ h
    exact d.step_immediate (h.map_of_isOpenEmbedding hf)

/-- The pulled-back dimension function `d.comp hf` is `d ∘ f`. -/
@[simp]
theorem DimensionFunction.comp_apply {Y : Type*} [TopologicalSpace Y] {f : Y → X}
    (hf : Topology.IsOpenEmbedding f) (d : DimensionFunction X) (y : Y) :
    d.comp hf y = d (f y) := rfl

end TopologicalSpace
