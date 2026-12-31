/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Immersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Quasi-compact opens around the image of a morphism
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Topology

universe w v u

namespace AlgebraicGeometry

/-- The image of a morphism with quasi-compact source inside an open subscheme is contained in a
quasi-compact open subscheme of that open. -/
lemma exists_compactOpen_covering_range {X Y : Scheme.{u}} (f : Y ⟶ X) [CompactSpace Y]
    {W : X.Opens} (hW : Set.range f.base ⊆ W) :
    ∃ U : X.Opens, IsCompact (U : Set X) ∧ U ≤ W ∧ Set.range f.base ⊆ U := by
  classical
  let A : Type _ := {V : X.affineOpens // (V : X.Opens) ≤ W}
  have hcover : Set.range f.base ⊆ ⋃ a : A, (a.1.1 : Set X) := by
    rintro x ⟨y, rfl⟩
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (hW ⟨y, rfl⟩) W.isOpen
    exact Set.mem_iUnion.2 ⟨⟨⟨V, hV⟩, hVW⟩, hxV⟩
  have hcompact : IsCompact (Set.range f.base) := isCompact_range f.continuous
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover (fun a : A ↦ (a.1.1 : Set X))
    (fun a ↦ (a.1.1).isOpen) hcover
  let J := {a : A // a ∈ s}
  let U : X.Opens := ⨆ a : J, (a.1.1 : X.Opens)
  have hcoe : (U : Set X) = ⋃ a : J, (a.1.1 : Set X) := by
    ext x
    simp [U, J, Set.mem_iUnion]
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [hcoe]
    exact isCompact_iUnion fun a ↦ (a.1.1).2.isCompact
  · exact iSup_le fun a ↦ a.1.2
  · intro x hx
    rw [hcoe]
    obtain ⟨a, hat, hax⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion.mpr ⟨⟨a, hat⟩, hax⟩

end AlgebraicGeometry
