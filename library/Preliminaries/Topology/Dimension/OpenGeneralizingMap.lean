/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/OpenGeneralizingMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.Topology.Dimension.SpecializingSurjection

/-!
# Krull dimension along an open generalizing map

Let `f : X → Y` be a continuous map for which `a ⤳ b` and `f a = f b` imply `a = b`. Such a map does
not raise the Krull dimension. If moreover `f` is open and generalizations lift along it, then an
open subset of `X` has the dimension of its image, and `X` has at a point the dimension of `Y` at
the image. Without the hypothesis the statements fail for a constant map.

## Main results

* `Topology.topologicalKrullDim_le_of_injOn_specializes`: the inequality of the dimensions.
* `Topology.topologicalKrullDim_image_eq_of_isOpen`: the dimension of an open set and of its image.
* `Topology.topologicalKrullDimAt_eq_of_isOpenMap_of_generalizingMap`: the dimensions at a point.
-/

@[expose] public section

open TopologicalSpace

namespace Topology

/-- A continuous map of a quasi-sober space to a Kolmogorov space which identifies no two distinct
points one of which specializes to the other does not raise the Krull dimension. -/
theorem topologicalKrullDim_le_of_injOn_specializes
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [QuasiSober X] [T0Space Y]
    (f : X → Y) (hf : Continuous f)
    (hnc : ∀ ⦃a b : X⦄, a ⤳ b → f a = f b → a = b) :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  let g (Z : IrreducibleCloseds X) : X := Z.isIrreducible.genericPoint
  have hg (Z : IrreducibleCloseds X) : closure {g Z} = (Z : Set X) :=
    Z.isIrreducible.closure_genericPoint Z.isClosed
  refine Order.krullDim_le_of_strictMono
    (fun Z ↦ IrreducibleCloseds.closureSingleton (f (g Z))) fun Z W h ↦ ?_
  have hs : g W ⤳ g Z := specializes_iff_closure_subset.mpr (by rw [hg, hg]; exact h.le)
  refine lt_of_le_of_ne (specializes_iff_closure_subset.mp (hs.map hf)) fun he ↦
    h.ne (IrreducibleCloseds.ext ?_)
  have hback : f (g Z) ⤳ f (g W) := specializes_iff_closure_subset.mpr (congrArg SetLike.coe he).ge
  rw [← hg Z, ← hg W, hnc hs ((hs.map hf).antisymm hback).eq]

/-- Along an open generalizing map between quasi-sober spaces, the target Kolmogorov, which
identifies no two distinct points one of which specializes to the other, an open subset of the
source has the Krull dimension of its image. -/
theorem topologicalKrullDim_image_eq_of_isOpen
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [QuasiSober X] [QuasiSober Y] [T0Space Y]
    (f : X → Y) (hf : Continuous f) (hop : IsOpenMap f) (hlift : GeneralizingMap f)
    (hnc : ∀ ⦃a b : X⦄, a ⤳ b → f a = f b → a = b)
    {W : Set X} (hW : IsOpen W) :
    topologicalKrullDim (↥W) = topologicalKrullDim (↥(f '' W)) := by
  have : QuasiSober (↥W) := hW.isOpenEmbedding_subtypeVal.quasiSober
  have : QuasiSober (↥(f '' W)) := (hop W hW).isOpenEmbedding_subtypeVal.quasiSober
  let g : ↥W → ↥(f '' W) := fun a ↦ ⟨f a.1, ⟨a.1, a.2, rfl⟩⟩
  have hgcont : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hgsurj : Function.Surjective g := by
    rintro ⟨y, ⟨a, ha, rfl⟩⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  have hglift : GeneralizingMap g := by
    intro a y hspec
    obtain ⟨a', ha', hfa'⟩ := hlift ((subtype_specializes_iff y (g a)).mp hspec)
    exact ⟨⟨a', ha'.mem_open hW a.2⟩,
      (subtype_specializes_iff _ a).mpr ha', Subtype.ext hfa'⟩
  have hgnc : ∀ ⦃a b : ↥W⦄, a ⤳ b → g a = g b → a = b := fun a b hab heq ↦
    Subtype.ext (hnc ((subtype_specializes_iff a b).mp hab) (congrArg Subtype.val heq))
  exact le_antisymm (topologicalKrullDim_le_of_injOn_specializes g hgcont hgnc)
    (topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
      g hgcont hgsurj (Or.inr hglift))

/-- An open generalizing map between quasi-sober spaces, the target Kolmogorov, which identifies no
two distinct points one of which specializes to the other preserves the Krull dimension at every
point. -/
theorem topologicalKrullDimAt_eq_of_isOpenMap_of_generalizingMap
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [QuasiSober X] [QuasiSober Y] [T0Space Y]
    (f : X → Y) (hf : Continuous f) (hop : IsOpenMap f) (hlift : GeneralizingMap f)
    (hnc : ∀ ⦃a b : X⦄, a ⤳ b → f a = f b → a = b) (a : X) :
    topologicalKrullDimAt X a = topologicalKrullDimAt Y (f a) := by
  unfold topologicalKrullDimAt
  refine le_antisymm (le_iInf fun V ↦ ?_) (le_iInf fun W ↦ ?_)
  · calc (⨅ W : {W : Set X // a ∈ W ∧ IsOpen W}, topologicalKrullDim (↥W.val))
        ≤ topologicalKrullDim (↥(f ⁻¹' V.1)) :=
          iInf_le _ (⟨f ⁻¹' V.1, V.2.1, V.2.2.preimage hf⟩ :
            {W : Set X // a ∈ W ∧ IsOpen W})
      _ = topologicalKrullDim (↥(f '' (f ⁻¹' V.1))) :=
          topologicalKrullDim_image_eq_of_isOpen f hf hop hlift hnc (V.2.2.preimage hf)
      _ ≤ topologicalKrullDim (↥V.1) :=
          (IsEmbedding.inclusion
            (Set.image_preimage_subset f V.1)).isInducing.topologicalKrullDim_le
  · calc (⨅ V : {V : Set Y // f a ∈ V ∧ IsOpen V}, topologicalKrullDim (↥V.val))
        ≤ topologicalKrullDim (↥(f '' W.1)) :=
          iInf_le _ (⟨f '' W.1, ⟨a, W.2.1, rfl⟩, hop W.1 W.2.2⟩ :
            {V : Set Y // f a ∈ V ∧ IsOpen V})
      _ = topologicalKrullDim (↥W.1) :=
          (topologicalKrullDim_image_eq_of_isOpen f hf hop hlift hnc W.2.2).symm

end Topology
