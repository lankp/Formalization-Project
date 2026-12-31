/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SerreAffinenessCriterion/Serre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.ClosedPoints

/-!
# Affine schemes and global functions

A quasi-compact scheme `X` is affine, if every closed point lies in an affine `X_r` for a global
function `r`, and if finitely many functions, whose `X_r` are affine and cover `X`, generate the
unit ideal.

## Main results

* `DCAG.SerreAffinenessCriterion.exists_isAffineOpen_basicOpen_mem_of_le`: it suffices that `X_r`
  lies in an affine open.
* `DCAG.SerreAffinenessCriterion.isAffine_of_forall_isClosed_singleton_of_span_eq_top`: the
  criterion.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01XF
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.SerreAffinenessCriterion

variable (X : Scheme.{u})

/-- If the affine opens `X_r` cover a quasi-compact scheme `X`, then finitely many of them do. -/
theorem exists_finset_isAffineOpen_basicOpen [CompactSpace X]
    (H : ∀ x : X, ∃ r : Γ(X, ⊤), IsAffineOpen (X.basicOpen r) ∧ x ∈ X.basicOpen r) :
    ∃ s : Finset Γ(X, ⊤), (∀ r ∈ s, IsAffineOpen (X.basicOpen r)) ∧
      (⨆ r ∈ s, X.basicOpen r) = ⊤ := by
  classical
  have hcov : (Set.univ : Set X) ⊆
      ⋃ t : {r : Γ(X, ⊤) // IsAffineOpen (X.basicOpen r)}, (X.basicOpen t.1 : Set X) := by
    intro x _
    obtain ⟨r, hr, hx⟩ := H x
    exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, hx⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun u : {r : Γ(X, ⊤) // IsAffineOpen (X.basicOpen r)} ↦ (X.basicOpen u.1 : Set X))
    (fun u ↦ (X.basicOpen u.1).2) hcov
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro r hr
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hr
    exact hu ▸ u.2
  · refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨u, hu, hxu⟩ : ∃ u ∈ t, x ∈ (X.basicOpen u.1 : Set X) := by
      simpa using ht (Set.mem_univ x)
    exact Opens.mem_iSup.mpr ⟨u.1, Opens.mem_iSup.mpr ⟨Finset.mem_image_of_mem _ hu, hxu⟩⟩

variable {X} in
/-- If `X_r` is contained in an affine open, then it is affine. -/
theorem isAffineOpen_basicOpen_of_le {U : X.Opens} (hU : IsAffineOpen U) (r : Γ(X, ⊤))
    (hrU : X.basicOpen r ≤ U) : IsAffineOpen (X.basicOpen r) := by
  have h := hU.basicOpen (X.presheaf.map (homOfLE (le_top (a := U))).op r)
  rwa [X.basicOpen_res, inf_eq_right.mpr hrU] at h

/-- If every closed point of a quasi-compact scheme `X` lies in some `X_r` that is contained in an
affine open, then every point lies in an affine `X_r`. -/
theorem exists_isAffineOpen_basicOpen_mem_of_le [CompactSpace X]
    (H : ∀ x : X, IsClosed ({x} : Set X) → ∃ r : Γ(X, ⊤), x ∈ X.basicOpen r ∧
      ∃ U : X.Opens, IsAffineOpen U ∧ X.basicOpen r ≤ U) (x : X) :
    ∃ r : Γ(X, ⊤), IsAffineOpen (X.basicOpen r) ∧ x ∈ X.basicOpen r :=
  exists_isAffineOpen_basicOpen_mem X
    (fun y hy ↦ (H y hy).imp fun r ⟨hyr, _U, hU, hrU⟩ ↦
      ⟨isAffineOpen_basicOpen_of_le hU r hrU, hyr⟩) x

/-- Let `X` be quasi-compact.  Suppose that every closed point lies in an affine `X_r`, and that
finitely many functions, whose `X_r` are affine and cover `X`, generate the unit ideal.  Then `X` is
affine. -/
theorem isAffine_of_forall_isClosed_singleton_of_span_eq_top [CompactSpace X]
    (H₁ : ∀ x : X, IsClosed ({x} : Set X) →
      ∃ r : Γ(X, ⊤), IsAffineOpen (X.basicOpen r) ∧ x ∈ X.basicOpen r)
    (H₂ : ∀ s : Finset Γ(X, ⊤), (∀ r ∈ s, IsAffineOpen (X.basicOpen r)) →
      (⨆ r ∈ s, X.basicOpen r) = ⊤ → Ideal.span (s : Set Γ(X, ⊤)) = ⊤) :
    IsAffine X := by
  obtain ⟨s, hs, hcov⟩ :=
    exists_finset_isAffineOpen_basicOpen X (exists_isAffineOpen_basicOpen_mem X H₁)
  exact isAffine_of_isAffineOpen_basicOpen (s : Set Γ(X, ⊤)) (H₂ s hs hcov) hs

end DCAG.SerreAffinenessCriterion
