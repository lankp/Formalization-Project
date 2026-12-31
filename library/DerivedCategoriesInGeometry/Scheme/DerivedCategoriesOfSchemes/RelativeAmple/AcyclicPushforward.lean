/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.SerreNatTransDevissage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedBelowDerivedDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import Preliminaries.DerivedCategories.AcyclicCohomology
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic

/-!
# Derived direct images of complexes with acyclic cohomology sheaves

Let `q : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes with `Y` quasi-compact.
There is an integer `d` such that the following holds for every `D` in `D_qc(X)` and every integer
`m`: if `R^p q_* H^j(D) = 0` for all `p > 0` and `j ≥ m - d`, then `H^i(Rq_* D) ≅ q_* H^i(D)` for
all `i ≥ m`.

## Main results

* `AlgebraicGeometry.exists_nonempty_homology_derivedPushforward_iso`: the statement above.

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 015J](https://stacks.math.columbia.edu/tag/015J)
-/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open DCAG.AlgebraicGeometry.ProperSupportCoherent (isGE_derivedPushforward
  nonempty_homology_derivedPushforward_single_zero)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (q : X ⟶ Y)

/-- `H^i(Rq_*(ℱ[-j])) ≅ R^{i - j} q_* ℱ`. -/
theorem nonempty_homology_derivedPushforward_singleFunctor_iso (F : X.Modules) (i j p : ℤ)
    (h : j + p = i) :
    Nonempty ((homologyFunctor Y.Modules i).obj ((derivedPushforwardModules q).obj
      ((singleFunctor X.Modules j).obj F)) ≅
        ((Scheme.Modules.pushforward q).rightDerivedPlus p).obj F) := by
  obtain ⟨e⟩ := nonempty_homology_derivedPushforward_single_zero q F p
  let e₁ := (((singleFunctors X.Modules).shiftIso (-j) j 0 (by lia)).app F).symm
  let e₂ := ((derivedPushforwardModules q).commShiftIso (-j)).app
    ((singleFunctor X.Modules 0).obj F)
  exact ⟨(homologyFunctor Y.Modules i).mapIso
      ((derivedPushforwardModules q).mapIso e₁ ≪≫ e₂) ≪≫
    ((homologyFunctor Y.Modules 0).shiftIso (-j) i p (by lia)).app _ ≪≫ e⟩

/-- Let `q : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes with `Y`
quasi-compact. There is an integer `d` such that, for every `D` in `D_qc(X)` and every integer `m`
with `R^p q_* H^j(D) = 0` for all `p > 0` and `j ≥ m - d`, one has `H^i(Rq_* D) ≅ q_* H^i(D)` for
all `i ≥ m`. -/
theorem exists_nonempty_homology_derivedPushforward_iso [QuasiCompact q] [QuasiSeparated q]
    [CompactSpace Y] :
    ∃ d : ℤ, 0 ≤ d ∧ ∀ (D : DerivedCategory X.Modules),
      (∀ j : ℤ, ((homologyFunctor X.Modules j).obj D).IsQuasicoherent) → ∀ m : ℤ,
      (∀ j : ℤ, m - d ≤ j → ∀ p : ℕ, 0 < p →
        IsZero (((Scheme.Modules.pushforward q).rightDerivedPlus (p : ℤ)).obj
          ((homologyFunctor X.Modules j).obj D))) →
      ∀ i : ℤ, m ≤ i → Nonempty ((homologyFunctor Y.Modules i).obj
        ((derivedPushforwardModules q).obj D) ≅
          (Scheme.Modules.pushforward q).obj ((homologyFunctor X.Modules i).obj D)) := by
  obtain ⟨N, hN⟩ := exists_isZero_homology_derivedPushforward q
  refine ⟨max N 0, le_max_right _ _, fun D hD m hac i hi ↦ ?_⟩
  let P : ObjectProperty X.Modules := fun M ↦ M.IsQuasicoherent
  have : P.IsClosedUnderIsomorphisms :=
    ⟨fun e h ↦ (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e h⟩
  obtain ⟨e⟩ := (derivedPushforwardModules q).nonempty_homology_obj_iso_of_acyclic_homology
    (P := P) (n₀ := m - max N 0) (m := m - 1)
    (fun Z hZ ↦ isQuasicoherent_of_isZero X Z hZ)
    (fun L hL hLle ↦ (DerivedCategory.isLE_iff _ _).2 fun j hj ↦
      hN L hL (m - max N 0 - 1) hLle j (by have := le_max_left N 0; lia))
    (fun L n hL ↦ isGE_derivedPushforward q L n hL)
    D hD (i := i) (by have := le_max_right N 0; lia) (by lia) fun j hj _ ↦
      (DerivedCategory.isLE_iff _ _).2 fun s hs ↦ by
        obtain ⟨e⟩ := nonempty_homology_derivedPushforward_singleFunctor_iso q
          ((homologyFunctor X.Modules j).obj D) s j ((s - j).toNat : ℤ) (by lia)
        exact (hac j hj (s - j).toNat (by lia)).of_iso e
  obtain ⟨e'⟩ := nonempty_homology_derivedPushforward_singleFunctor_iso q
    ((homologyFunctor X.Modules i).obj D) i i 0 (by lia)
  exact ⟨e ≪≫ e' ≪≫ DCAG.AlgebraicGeometry.HigherDirectImage.higherDirectImageZeroIso q _⟩

end AlgebraicGeometry
