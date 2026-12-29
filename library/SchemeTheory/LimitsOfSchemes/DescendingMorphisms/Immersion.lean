/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Immersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.ClosedImmersion

/-!
# Immersions descend to a finite stage

Let a scheme be the limit of a cofiltered diagram of schemes with affine transition morphisms. If
a morphism over one stage is locally of finite type and becomes an immersion after base change to
the limit, then it is an immersion after base change to some later stage.

## Main results

* `AlgebraicGeometry.exists_compactOpen_covering_range` shrinks an open containing the image of a
  quasi-compact scheme to a quasi-compact one.

## Implementation notes

Schemes over a stage are represented by objects of its over category, and base change by
`CategoryTheory.Over.pullback`. A morphism `i ⟶ i₀` represents a later stage in the cofiltered
indexing category, generalizing the directed system of the source. The index category is
essentially small relative to the scheme universe, as required for descent along this limit.

An immersion factors as a closed immersion into an open subscheme. The proof chooses a
quasi-compact open of the limit containing the image, descends it to a quasi-compact open of a
stage, and applies the descent of closed immersions to the resulting factorisation.

## References

* [Stacks Project, Tag 0GTB](https://stacks.math.columbia.edu/tag/0GTB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Topology

universe w v u

namespace AlgebraicGeometry

/-! ### Factoring an immersion through a quasi-compact open -/

/-- The image of a morphism with quasi-compact source inside an open subscheme is contained in a
quasi-compact open subscheme of that open.

This is the step "since `Spec A` is quasi-compact we may replace `W` by a quasi-compact open
still containing the image" that opens several of the limit arguments of Stacks 32.13 and 32.14:
the descent of an open subscheme to a finite stage ([Stacks, Tag 01Z4] (1), Mathlib's
`AlgebraicGeometry.exists_preimage_eq`) applies only to a *quasi-compact* open, while the
statements being proved quantify over an arbitrary one. -/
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
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover (fun a : A => (a.1.1 : Set X))
    (fun a => (a.1.1).isOpen) hcover
  let J := {a : A // a ∈ s}
  let U : X.Opens := ⨆ a : J, (a.1.1 : X.Opens)
  have hcoe : (U : Set X) = ⋃ a : J, (a.1.1 : Set X) := by
    ext x
    simp [U, J, Set.mem_iUnion]
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [hcoe]
    exact isCompact_iUnion fun a => (a.1.1).2.isCompact
  · exact iSup_le fun a => a.1.2
  · intro x hx
    rw [hcoe]
    obtain ⟨a, hat, hax⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion.mpr ⟨⟨a, hat⟩, hax⟩

end AlgebraicGeometry
