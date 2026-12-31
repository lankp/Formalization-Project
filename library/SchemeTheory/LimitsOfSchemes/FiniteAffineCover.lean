/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/LocalDescentRefine.lean (in part),
StacksFrontier/AlgebraicGeometry/NoetherianApproximation/Reduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Finite affine covers of a quasi-compact scheme
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- In a quasi-compact scheme, finitely many affine opens can be added to any open subscheme so as
to cover the whole scheme. -/
lemma exists_finite_affineOpens_sup_eq_top (S : Scheme.{u}) [CompactSpace S] (U : S.Opens) :
    ∃ (n : ℕ) (A : Fin n → S.affineOpens), U ⊔ ⨆ l, (A l : S.Opens) = ⊤ := by
  classical
  have hcover : (U : Set S)ᶜ ⊆ ⋃ V : S.affineOpens, (V : Set S) := by
    intro x _
    have hx : x ∈ (⨆ V : S.affineOpens, (V : S.Opens)) := by
      rw [iSup_affineOpens_eq_top]
      trivial
    obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact Set.mem_iUnion.mpr ⟨V, hV⟩
  obtain ⟨t, ht⟩ := U.2.isClosed_compl.isCompact.elim_finite_subcover
    (fun V : S.affineOpens ↦ (V : Set S)) (fun V ↦ V.1.2) hcover
  refine ⟨t.card, fun l ↦ (t.equivFin.symm l).1, top_unique fun x _ ↦ ?_⟩
  by_cases hx : x ∈ U
  · exact TopologicalSpace.Opens.mem_sup.mpr (Or.inl hx)
  · obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (ht hx)
    refine TopologicalSpace.Opens.mem_sup.mpr
      (Or.inr (TopologicalSpace.Opens.mem_iSup.mpr ⟨t.equivFin ⟨V, hV⟩, ?_⟩))
    simpa using hxV

end AlgebraicGeometry.Scheme

namespace DCAG.AlgebraicGeometry.ModuleLimits

/-- A quasi-compact scheme is covered by finitely many affine opens, indexed by a type in the
scheme's own universe. -/
theorem exists_finite_affineOpen_cover (X : Scheme.{u}) [CompactSpace X] :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → X.Opens),
      (∀ a, IsAffineOpen (V a)) ∧ ∀ x : X, ∃ a, x ∈ V a := by
  obtain ⟨s, hs, hu⟩ :=
    AlgebraicGeometry.isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens
      (X := X) (U := (Set.univ : Set X)) |>.mp ⟨isCompact_univ, isOpen_univ⟩
  refine ⟨{U : X.affineOpens // U ∈ s}, hs.to_subtype, fun a ↦ a.1.1, fun a ↦ a.1.2,
    fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (hu ▸ Set.mem_univ x)
  exact ⟨⟨U, hU⟩, hxU⟩

end DCAG.AlgebraicGeometry.ModuleLimits
