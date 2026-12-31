/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/ReducedSubschemeStalkInf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme

/-!
# The stalks of a finite intersection of ideal sheaves

On a locally Noetherian scheme, the stalk of a finite intersection of ideal sheaves is the
intersection of the stalks.

## Main results

* `AlgebraicGeometry.IdealSheafData.stalk_iInf_fin`

## References

* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Localization commutes with finite intersections of ideals. -/
private theorem map_iInf_of_isLocalization {R S : Type*} [CommRing R] [CommRing S]
    (M : Submonoid R) [Algebra R S] [IsLocalization M S] {m : ℕ} (I : Fin m → Ideal R) :
    (⨅ j, I j).map (algebraMap R S) = ⨅ j, (I j).map (algebraMap R S) := by
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (IsLocalization.mapFrameHom M S) Finset.univ I

/-- On a locally Noetherian scheme, the stalk of a finite intersection of ideal sheaves is the
intersection of the stalks. -/
theorem IdealSheafData.stalk_iInf_fin
    {X : Scheme.{u}} [IsLocallyNoetherian X] {m : ℕ} (F : Fin m → X.IdealSheafData) (x : X) :
    IdealSheafData.stalk (⨅ j, F j) x = ⨅ j, IdealSheafData.stalk (F j) x := by
  obtain ⟨U, hU, hxU, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) (by simp)
  simp_rw [IdealSheafData.stalk_eq_map_germ _ x ⟨U, hU⟩ hxU]
  rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  exact @map_iInf_of_isLocalization _ _ _ _
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (X.presheaf.algebra_section_stalk ⟨x, hxU⟩)
    (hU.isLocalization_stalk ⟨x, hxU⟩) m _

end AlgebraicGeometry

end
