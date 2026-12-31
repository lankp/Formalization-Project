/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/FiniteTypeIdealSheafOfOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import SchemeTheory.CohomologyOfSchemes.IdealPowerHomColimit.Restriction
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleSectionsBaseChange
public import SchemeTheory.PropertiesOfSchemes.ExtendIdealSheaf

/-!
# A quasi-compact open as the complement of an ideal sheaf of finite type

## Main results

* `AlgebraicGeometry.exists_isFiniteType_support_eq_compl`: (2) ⇒ (4) of [Stacks, Tag 01PH]; the
  converse is `AlgebraicGeometry.isCompact_of_isFiniteType_of_support_eq_compl`.

## References

* [Stacks Project, Tag 01PH](https://stacks.math.columbia.edu/tag/01PH)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- On a quasi-compact and quasi-separated scheme, an ideal sheaf that is the unit ideal on finitely
many affine opens contains one of finite type with the same property. -/
theorem exists_isFiniteType_forall_ideal_eq_top [CompactSpace X] [QuasiSeparatedSpace X]
    (K : X.IdealSheafData) {s : Set X.affineOpens} (hs : s.Finite)
    (hK : ∀ W ∈ s, K.ideal W = ⊤) :
    ∃ J : X.IdealSheafData, J ≤ K ∧ J.IsFiniteType ∧ ∀ W ∈ s, J.ideal W = ⊤ := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨⊥, bot_le, fun _ ↦ Submodule.fg_bot, by simp⟩
  | @insert W s hW hs ih =>
    obtain ⟨J, hJK, hJft, hJtop⟩ := ih fun V hV ↦ hK V (Set.mem_insert_of_mem _ hV)
    obtain ⟨J', hJ'K, hJ'fg, hJ'one⟩ :=
      DCAG.IdealSheaf.exists_fg_le_of_mem K W.2 (a := 1)
        (by rw [hK W (Set.mem_insert _ _)]; exact Submodule.mem_top)
    refine ⟨J ⊔ J', sup_le hJK hJ'K, fun V ↦ Submodule.FG.sup (hJft V) (hJ'fg V),
      fun V hV ↦ ?_⟩
    have hsup : (J ⊔ J').ideal V = J.ideal V ⊔ J'.ideal V := rfl
    rw [hsup]
    rcases Set.mem_insert_iff.mp hV with rfl | hV
    · exact (Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup_right hJ'one)
    · rw [hJtop V hV, top_sup_eq]

/-- A quasi-compact open of a quasi-compact and quasi-separated scheme is the complement of the
support of an ideal sheaf of finite type. -/
@[stacks 01PH "(2) ⟹ (4)"]
theorem exists_isFiniteType_support_eq_compl (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (U : X.Opens) (hU : IsCompact (U : Set X)) :
    ∃ I : X.IdealSheafData, I.IsFiniteType ∧ (I.support : Set X) = (U : Set X)ᶜ := by
  obtain ⟨s, hs, hcover⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hU
  set Z : Closeds X := ⟨(U : Set X)ᶜ, U.2.isClosed_compl⟩ with hZ
  have hsub : ∀ W ∈ s, (W : X.Opens) ≤ U := fun W hW ↦
    (le_iSup₂ (f := fun (i : X.affineOpens) (_ : i ∈ s) ↦ (i : X.Opens)) W hW).trans hcover.ge
  have hKtop : ∀ W ∈ s, (vanishingIdeal Z).ideal W = ⊤ := fun W hW ↦
    Scheme.IdealSheafData.ideal_eq_top_of_disjoint_support (vanishingIdeal Z) W
      (by
        rw [show (((vanishingIdeal Z).support : Closeds X) : Set X) = (U : Set X)ᶜ from rfl]
        exact Set.disjoint_compl_right_iff_subset.mpr (hsub W hW))
  obtain ⟨I, hIK, hIft, hItop⟩ :=
    exists_isFiniteType_forall_ideal_eq_top (vanishingIdeal Z) hs hKtop
  refine ⟨I, hIft, Set.Subset.antisymm (fun x hx hxU ↦ ?_) ?_⟩
  · rw [hcover] at hxU
    obtain ⟨W, hxW⟩ := Opens.mem_iSup.mp hxU
    obtain ⟨hW, hxW⟩ := Opens.mem_iSup.mp hxW
    replace hx : x ∈ I.support := hx
    rw [mem_support_iff_of_mem (U := W) hxW, hItop W hW, Submodule.top_coe,
      X.zeroLocus_univ] at hx
    exact hx hxW
  · exact le_support_iff_le_vanishingIdeal.mpr hIK

end AlgebraicGeometry
