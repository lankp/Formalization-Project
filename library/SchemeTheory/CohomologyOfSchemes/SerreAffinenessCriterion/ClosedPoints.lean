/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SerreAffinenessCriterion/ClosedPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine

/-!
# Affine basic opens around closed points

Let `X` be a quasi-compact scheme such that every closed point lies in an affine `X_r` for a global
function `r`.  Then every point does: a nonempty closed subset of `X` contains a closed point.

## Main results

* `DCAG.SerreAffinenessCriterion.exists_isClosed_singleton_mem`: closed points of closed subsets.
* `DCAG.SerreAffinenessCriterion.exists_isAffineOpen_basicOpen_mem`: the statement on affine opens.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 005E, 01XF
-/

@[expose] public section

open TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.SerreAffinenessCriterion

/-- A nonempty closed subset of a quasi-compact Kolmogorov space contains a point that is closed in
the space. -/
theorem exists_isClosed_singleton_mem {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T0Space X] {S : Set X} (hS : IsClosed S) (hne : S.Nonempty) :
    ∃ x ∈ S, IsClosed ({x} : Set X) := by
  obtain ⟨V, hVS, hVne, hVcl, hmin⟩ := hS.exists_minimal_nonempty_closed_subset hne
  obtain ⟨x, hx⟩ := hVne
  refine ⟨x, hVS hx, ?_⟩
  have key : ∀ y ∈ V, closure ({y} : Set X) = V := fun y hy ↦
    hmin _ (hVcl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hy))
      ⟨y, subset_closure rfl⟩ isClosed_closure
  have hV : V = {x} :=
    Set.eq_singleton_iff_unique_mem.mpr
      ⟨hx, fun y hy ↦ (inseparable_iff_closure_eq.mpr ((key y hy).trans (key x hx).symm)).eq⟩
  exact hV ▸ hVcl

variable (X : Scheme.{u})

/-- The union of the affine opens `X_r`, for global functions `r`. -/
def affineLocus : X.Opens :=
  ⨆ r : {r : Γ(X, ⊤) // IsAffineOpen (X.basicOpen r)}, X.basicOpen r.1

variable {X} in
/-- A point is in the affine locus if and only if it lies in an affine `X_r`. -/
theorem mem_affineLocus_iff {x : X} :
    x ∈ affineLocus X ↔
      ∃ r : Γ(X, ⊤), IsAffineOpen (X.basicOpen r) ∧ x ∈ X.basicOpen r := by
  refine ⟨fun hx ↦ ?_, fun ⟨r, hr, hx⟩ ↦ Opens.mem_iSup.mpr ⟨⟨r, hr⟩, hx⟩⟩
  obtain ⟨r, hr⟩ := Opens.mem_iSup.mp hx
  exact ⟨r.1, r.2, hr⟩

/-- If every closed point of a quasi-compact scheme lies in an affine `X_r`, then every point does.
-/
theorem exists_isAffineOpen_basicOpen_mem [CompactSpace X]
    (H : ∀ x : X, IsClosed ({x} : Set X) →
      ∃ r : Γ(X, ⊤), IsAffineOpen (X.basicOpen r) ∧ x ∈ X.basicOpen r) (x : X) :
    ∃ r : Γ(X, ⊤), IsAffineOpen (X.basicOpen r) ∧ x ∈ X.basicOpen r := by
  rw [← mem_affineLocus_iff]
  by_contra hx
  obtain ⟨y, hy, hycl⟩ :=
    exists_isClosed_singleton_mem (isClosed_compl_iff.mpr (affineLocus X).2) ⟨x, hx⟩
  exact hy (mem_affineLocus_iff.mpr (H y hycl))

end DCAG.SerreAffinenessCriterion
