/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeIdealSheafDirected/Extension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Capture
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Operations

/-!
# Ideal sheaves of finite type below a pullback

## Main results

* `DCAG.FiniteTypeIdealSheaf.exists_isFiniteType_le_of_le_comap`: for a morphism `φ : T ⟶ Y` from a
  quasi-compact to a quasi-compact and quasi-separated scheme, an ideal sheaf of finite type
  contained in the pullback of `K` is contained in the pullback of one of finite type contained in
  `K`.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01PG](https://stacks.math.columbia.edu/tag/01PG)
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.FiniteTypeIdealSheaf

variable {Y : Scheme.{u}}

/-- A finite supremum of ideal sheaves of finite type is of finite type. -/
theorem isFiniteType_finset_sup {X : Scheme.{u}} {α : Type*} (s : Finset α)
    (f : α → X.IdealSheafData) (h : ∀ a ∈ s, (f a).IsFiniteType) :
    (s.sup f).IsFiniteType :=
  Finset.sup_induction isFiniteType_bot (fun _ ha _ hb ↦ ha.sup hb) h

/-- On a quasi-compact scheme, an ideal sheaf that over each affine open `A` is contained in the
pullback of `F A` is contained in the pullback of the supremum of finitely many of the `F A`. -/
private theorem exists_finset_le_comap_sup {X Z : Scheme.{u}} [CompactSpace X] (φ : X ⟶ Z)
    (I : X.IdealSheafData) (F : X.affineOpens → Z.IdealSheafData)
    (h : ∀ A, I.ideal A ≤ ((F A).comap φ).ideal A) :
    ∃ σ : Finset X.affineOpens, I ≤ (σ.sup F).comap φ := by
  obtain ⟨σ, hσ⟩ := (IsOpenCover.mk (iSup_affineOpens_eq_top X)).exists_finite_of_compactSpace
  refine ⟨σ, Scheme.IdealSheafData.le_of_iSup_eq_top (fun A : σ ↦ (A.1 : X.affineOpens))
    hσ.iSup_eq_top fun A ↦ (h A.1).trans ?_⟩
  exact Scheme.IdealSheafData.comap_mono φ (Finset.le_sup (f := F) A.2) _

/-- Let `φ : T ⟶ Y` be a morphism from a quasi-compact to a quasi-compact and quasi-separated
scheme, `K` an ideal sheaf on `Y` and `J` one of finite type on `T` contained in the pullback of
`K`. Then `J` is contained in the pullback of an ideal sheaf of finite type contained in `K`. -/
theorem exists_isFiniteType_le_of_le_comap {T : Scheme.{u}} [CompactSpace T] [CompactSpace Y]
    [QuasiSeparatedSpace Y] (φ : T ⟶ Y) (K : Y.IdealSheafData) (J : T.IdealSheafData)
    (hJ : J.IsFiniteType) (hJK : J ≤ K.comap φ) :
    ∃ J₀ : Y.IdealSheafData, J₀.IsFiniteType ∧ J₀ ≤ K ∧ J ≤ J₀.comap φ := by
  classical
  let ι := {J' : Y.IdealSheafData // J'.IsFiniteType ∧ J' ≤ K}
  have hc : K.comap φ = ⨆ s : ι, s.1.comap φ := by
    conv_lhs => rw [← iSup_isFiniteType_eq K]
    exact (Scheme.IdealSheafData.map_gc φ).l_iSup
  have hsup : ∀ t : Finset ι, (t.sup (fun s : ι ↦ s.1)).IsFiniteType ∧
      t.sup (fun s : ι ↦ s.1) ≤ K := fun t ↦
    ⟨isFiniteType_finset_sup t _ fun s _ ↦ s.2.1, Finset.sup_le fun s _ ↦ s.2.2⟩
  have key : ∀ U : T.affineOpens, ∃ t : Finset ι,
      J.ideal U ≤ ((t.sup fun s : ι ↦ s.1).comap φ).ideal U := by
    intro U
    have h1 : J.ideal U ≤ ⨆ s : ι, (s.1.comap φ).ideal U := by
      simpa only [hc, Scheme.IdealSheafData.ideal_iSup, iSup_apply] using hJK U
    obtain ⟨t, ht⟩ := IsCompactElement.exists_finset_of_le_iSup
      ((Submodule.fg_iff_compact _).mp (hJ U)) _ h1
    refine ⟨t, ht.trans (iSup₂_le fun s hs ↦ ?_)⟩
    exact Scheme.IdealSheafData.comap_mono φ (Finset.le_sup (f := fun s : ι ↦ s.1) hs) U
  choose t ht using key
  obtain ⟨σ, hσ⟩ := exists_finset_le_comap_sup φ J (fun U ↦ (t U).sup fun s : ι ↦ s.1) ht
  exact ⟨σ.sup fun U ↦ (t U).sup fun s : ι ↦ s.1,
    isFiniteType_finset_sup σ _ fun U _ ↦ (hsup (t U)).1,
    Finset.sup_le fun U _ ↦ (hsup (t U)).2, hσ⟩

end DCAG.FiniteTypeIdealSheaf
