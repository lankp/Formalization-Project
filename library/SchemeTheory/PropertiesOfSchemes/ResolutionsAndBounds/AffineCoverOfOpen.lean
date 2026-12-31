/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/AffineCoverOfOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Covers by an open and finitely many affine opens

## Main results

* `AlgebraicGeometry.exists_finset_affineOpens_sup_eq_top`: a quasi-compact scheme is the union of a
  given open and finitely many affine opens.
* `AlgebraicGeometry.isCompact_sup_biSup_affineOpens`: the union of a quasi-compact open and
  finitely many affine opens is quasi-compact.
* `AlgebraicGeometry.quasiCompact_opens_ι`: the inclusion of a quasi-compact open of a
  quasi-separated scheme is quasi-compact.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The set underlying the union of an open and finitely many affine opens. -/
private theorem coe_sup_biSup_affineOpens (U : X.Opens) (s : Finset X.affineOpens) :
    (U ⊔ ⨆ V ∈ s, (V : X.Opens) : X.Opens).1
      = U.1 ∪ ⋃ V ∈ s, ((V : X.Opens) : Set X) := by
  simp

/-- A quasi-compact scheme is the union of a given open and finitely many affine opens. -/
theorem exists_finset_affineOpens_sup_eq_top [CompactSpace X] (U : X.Opens) :
    ∃ s : Finset X.affineOpens, U ⊔ (⨆ V ∈ s, (V : X.Opens)) = ⊤ := by
  classical
  have hcover : (⨆ V : X.affineOpens, (V : X.Opens)) = ⊤ := iSup_affineOpens_eq_top X
  have hsub : (Set.univ : Set X) ⊆ ⋃ V : X.affineOpens, ((V : X.Opens) : Set X) := by
    intro x _
    have hx : x ∈ (⨆ V : X.affineOpens, (V : X.Opens)) := by rw [hcover]; trivial
    simpa using hx
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun V : X.affineOpens ↦ ((V : X.Opens) : Set X)) (fun V ↦ (V : X.Opens).2) hsub
  refine ⟨s, Opens.ext ?_⟩
  exact (coe_sup_biSup_affineOpens U s).trans
    (Set.univ_subset_iff.mp (hs.trans Set.subset_union_right))

/-- The union of a quasi-compact open and finitely many affine opens is quasi-compact. -/
theorem isCompact_sup_biSup_affineOpens {U : X.Opens} (hU : IsCompact U.1)
    (s : Finset X.affineOpens) :
    IsCompact ((U ⊔ ⨆ V ∈ s, (V : X.Opens)) : X.Opens).1 := by
  classical
  rw [coe_sup_biSup_affineOpens]
  exact hU.union (s.isCompact_biUnion fun V _ ↦ V.2.isCompact)

/-- The inclusion of a quasi-compact open of a quasi-separated scheme is quasi-compact ([EGA, IV
1.2.7]). -/
@[ega "IV 1.2.7" "b′ ⇒ b"]
theorem quasiCompact_opens_ι [QuasiSeparatedSpace X] {U : X.Opens} (hU : IsCompact U.1) :
    QuasiCompact U.ι :=
  quasiCompact_iff_isSpectralMap.mpr
    (IsRetrocompact_iff_isSpectralMap_subtypeVal.mp (hU.isRetrocompact U.2))

end AlgebraicGeometry
