/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/AffineCoverVanishing/CoveringNumber.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.Tags.StacksAttribute

/-!
# The affine covering number of an open subscheme

* `AlgebraicGeometry.minimalAffineCoverCardinality`: the least number of affine opens that cover an
  open subscheme.
* `AlgebraicGeometry.exists_fin_affine_cover_of_isCompact`,
  `AlgebraicGeometry.exists_affine_cover_card_eq`: a quasi-compact open subscheme has a finite
  affine open covering, and one whose number of members is the affine covering number.

## References

* [Stacks Project, Tag 01XI](https://stacks.math.columbia.edu/tag/01XI)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- The least number of affine opens in a finite affine open cover of an open subscheme `U`,
and zero if `U` has no finite affine open cover. -/
noncomputable def minimalAffineCoverCardinality {X : Scheme.{u}} (U : X.Opens) : ℕ :=
  sInf {n : ℕ | ∃ V : Fin n → X.Opens, (∀ i, IsAffineOpen (V i)) ∧ iSup V = U}

add_to_stacks 01XI "affine covering number" AlgebraicGeometry.minimalAffineCoverCardinality

/-- A quasi-compact open subscheme has a finite affine open cover indexed by a `Fin`. -/
theorem exists_fin_affine_cover_of_isCompact {X : Scheme.{u}} (U : X.Opens)
    (hU : IsCompact (U : Set X)) :
    ∃ n, ∃ V : Fin n → X.Opens, (∀ i, IsAffineOpen (V i)) ∧ iSup V = U := by
  classical
  obtain ⟨Us, hUs, hUs_finite, hUs_sup⟩ :=
    X.isBasis_affineOpens.exists_finite_of_isCompact hU
  let _ : Fintype Us := hUs_finite.fintype
  let e := Fintype.equivFin Us
  refine ⟨Fintype.card Us, (fun i ↦ (e.symm i).val), fun i ↦ hUs (e.symm i).property, ?_⟩
  refine le_antisymm ?_ ?_
  · rw [hUs_sup, sSup_eq_iSup]
    exact iSup_le fun i ↦ le_iSup_of_le (e.symm i).val
      (le_iSup_of_le (e.symm i).property le_rfl)
  · rw [hUs_sup, sSup_eq_iSup]
    refine iSup_le fun V ↦ iSup_le fun hV ↦ ?_
    exact le_iSup_of_le (e ⟨V, hV⟩) (by simp)

/-- A quasi-compact open subscheme has an affine open covering whose number of members is the affine
covering number. -/
theorem exists_affine_cover_card_eq {X : Scheme.{u}} (U : X.Opens)
    (hU : IsCompact (U : Set X)) :
    ∃ V : Fin (minimalAffineCoverCardinality U) → X.Opens,
      (∀ i, IsAffineOpen (V i)) ∧ iSup V = U :=
  Nat.sInf_mem (exists_fin_affine_cover_of_isCompact U hU)

/-- A quasi-compact open subscheme with affine covering number zero is empty. -/
theorem eq_bot_of_minimalAffineCoverCardinality_eq_zero {X : Scheme.{u}} (U : X.Opens)
    (hU : IsCompact (U : Set X)) (h : minimalAffineCoverCardinality U = 0) : U = ⊥ := by
  have hcover := exists_affine_cover_card_eq U hU
  rw [h] at hcover
  obtain ⟨V, -, hV⟩ := hcover
  simpa using hV.symm

/-- A nonempty finite intersection of quasi-compact opens contained in a quasi-separated open is
quasi-compact. -/
theorem isCompact_finset_inf {X : Scheme.{u}} {ι : Type*} {Z : X.Opens}
    (hZ : IsQuasiSeparated (Z : Set X)) (V : ι → X.Opens) (hVZ : ∀ i, V i ≤ Z)
    (hVc : ∀ i, IsCompact ((V i : X.Opens) : Set X)) {J : Finset ι} (hJ : J.Nonempty) :
    IsCompact ((J.inf V : X.Opens) : Set X) := by
  classical
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hVc a
  | cons a s ha hs ih =>
    obtain ⟨b, hb⟩ := hs
    rw [Finset.inf_cons]
    exact hZ _ _ (hVZ a) (V a).2 (hVc a) ((Finset.inf_le hb).trans (hVZ b)) (s.inf V).2 ih

end AlgebraicGeometry

end
