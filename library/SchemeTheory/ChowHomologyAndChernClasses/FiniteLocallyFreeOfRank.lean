/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/VoevodskyNilpotence/SmashPowerSymmetricPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank

/-!
# Finite locally free morphisms of positive rank are surjective

## Main results

* `DCAG.Chow.surjective_of_isFiniteLocallyFreeOfRank`: a finite locally free morphism of positive
  degree is surjective.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Chow

/-- A finite locally free morphism is finite, flat and locally of finite presentation. -/
private theorem isFinite_flat_locallyOfFinitePresentation_of_isFiniteLocallyFreeOfRank
    {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ) [DCAG.Morphisms.IsFiniteLocallyFreeOfRank f d] :
    IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f :=
  (DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f).mp
    (DCAG.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f d)

/-- A finite locally free morphism of positive degree is surjective. -/
theorem surjective_of_isFiniteLocallyFreeOfRank {X Y : Scheme.{u}} (f : X ⟶ Y) {d : ℕ}
    (hd : 0 < d) [DCAG.Morphisms.IsFiniteLocallyFreeOfRank f d] : Surjective f := by
  have h := isFinite_flat_locallyOfFinitePresentation_of_isFiniteLocallyFreeOfRank f d
  have : IsFinite f := h.1
  have : Flat f := h.2.1
  refine f.one_le_finrank_iff_surjective.mp fun y ↦ ?_
  rw [(DCAG.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq f d).mp inferInstance y]
  exact hd

end DCAG.Chow
