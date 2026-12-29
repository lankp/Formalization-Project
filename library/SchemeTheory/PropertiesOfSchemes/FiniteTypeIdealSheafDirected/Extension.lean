/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeIdealSheafDirected/Extension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.BlowingUp.FiniteTypeIdealSheaf
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Capture

/-!
# Extending a finite type sheaf of ideals from a quasi-compact open, below a given one

Let `Y` be a quasi-compact and quasi-separated scheme, `K` a quasi-coherent sheaf of ideals on
`Y`, `U ⊆ Y` a quasi-compact open and `D` a finite type sheaf of ideals on `U` contained in
`K|_U`.  Then there is a finite type sheaf of ideals `J ⊆ K` on `Y` whose restriction to `U`
is exactly `D`.  In terms of closed subschemes: a closed subscheme of finite presentation of
`U` containing `V(K) ∩ U` extends to a closed subscheme of finite presentation of `Y`
containing `V(K)`.

This is the extension step of Properties, Tag 01PF read at a sheaf of ideals, with the extra
constraint that the extension stays below a prescribed quasi-coherent sheaf of ideals.  It is the
scheme input of the finite presentation approximation of closed subspaces of a quasi-compact
quasi-separated algebraic space, through which Stacks 0860 reaches the second centre of
Stacks 085N.

## Implementation notes

The extension is captured inside `K ⊓ D.map U.ι`: its restriction to `U` lies below
`(D.map U.ι).comap U.ι ≤ D` by the Galois connection, which gives the upper bound for free,
and the generators of `D` over a finite affine cover of `U` lie in it, which the capture lemma
`DCAG.FiniteTypeIdealSheaf.exists_isFiniteType_le_forall_mem` turns into the lower bound.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01PG](https://stacks.math.columbia.edu/tag/01PG)
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.FiniteTypeIdealSheaf

variable {Y : Scheme.{u}}

/-- A finite supremum of finite type sheaves of ideals is of finite type. -/
theorem isFiniteType_finset_sup {X : Scheme.{u}} {α : Type*} (s : Finset α)
    (f : α → X.IdealSheafData) (h : ∀ a ∈ s, (f a).IsFiniteType) :
    (s.sup f).IsFiniteType :=
  Finset.sup_induction isFiniteType_bot (fun _ ha _ hb => ha.sup hb) h

/-- On a compact scheme, an ideal sheaf contained affine-locally in the pullback of `F A` lies in
the pullback of a finite supremum of the `F A`. -/
private theorem exists_finset_le_comap_sup {X Z : Scheme.{u}} [CompactSpace X] (φ : X ⟶ Z)
    (I : X.IdealSheafData) (F : X.affineOpens → Z.IdealSheafData)
    (h : ∀ A, I.ideal A ≤ ((F A).comap φ).ideal A) :
    ∃ σ : Finset X.affineOpens, I ≤ (σ.sup F).comap φ := by
  obtain ⟨σ, hσ⟩ := (IsOpenCover.mk (iSup_affineOpens_eq_top X)).exists_finite_of_compactSpace
  refine ⟨σ, Scheme.IdealSheafData.le_of_iSup_eq_top (fun A : σ => (A.1 : X.affineOpens))
    hσ.iSup_eq_top fun A => (h A.1).trans ?_⟩
  exact Scheme.IdealSheafData.comap_mono φ (Finset.le_sup (f := F) A.2) _

/-- **A finite type sheaf of ideals below a pulled back sheaf of ideals is captured by a finite
type one.**  Let `φ : T ⟶ Y` be a morphism from a quasi-compact scheme to a quasi-compact
quasi-separated scheme, `K` a sheaf of ideals on `Y` and `J ≤ φ⁻¹K` a finite type sheaf of
ideals on `T`.  Then some finite type sheaf of ideals `J₀ ≤ K` on `Y` already has `J ≤ φ⁻¹J₀`.

`K` is the directed supremum of the finite type sheaves of ideals below it
(`DCAG.FiniteTypeIdealSheaf.iSup_isFiniteType_eq`, Properties, Tag 01PG), the inverse image
preserves suprema, and a finitely generated ideal below a supremum lies below a finite part of
it; a finite affine cover of `T` finishes the argument. -/
theorem exists_isFiniteType_le_of_le_comap {T : Scheme.{u}} [CompactSpace T] [CompactSpace Y]
    [QuasiSeparatedSpace Y] (φ : T ⟶ Y) (K : Y.IdealSheafData) (J : T.IdealSheafData)
    (hJ : J.IsFiniteType) (hJK : J ≤ K.comap φ) :
    ∃ J₀ : Y.IdealSheafData, J₀.IsFiniteType ∧ J₀ ≤ K ∧ J ≤ J₀.comap φ := by
  classical
  let ι := {J' : Y.IdealSheafData // J'.IsFiniteType ∧ J' ≤ K}
  have hc : K.comap φ = ⨆ s : ι, s.1.comap φ := by
    conv_lhs => rw [← iSup_isFiniteType_eq K]
    exact (Scheme.IdealSheafData.map_gc φ).l_iSup
  have hsup : ∀ t : Finset ι, (t.sup (fun s : ι => s.1)).IsFiniteType ∧
      t.sup (fun s : ι => s.1) ≤ K := fun t =>
    ⟨isFiniteType_finset_sup t _ fun s _ => s.2.1, Finset.sup_le fun s _ => s.2.2⟩
  have key : ∀ U : T.affineOpens, ∃ t : Finset ι,
      J.ideal U ≤ ((t.sup fun s : ι => s.1).comap φ).ideal U := by
    intro U
    have h1 : J.ideal U ≤ ⨆ s : ι, (s.1.comap φ).ideal U := by
      simpa only [hc, Scheme.IdealSheafData.ideal_iSup, iSup_apply] using hJK U
    obtain ⟨t, ht⟩ := IsCompactElement.exists_finset_of_le_iSup
      ((Submodule.fg_iff_compact _).mp (hJ U)) _ h1
    refine ⟨t, ht.trans (iSup₂_le fun s hs => ?_)⟩
    exact Scheme.IdealSheafData.comap_mono φ (Finset.le_sup (f := fun s : ι => s.1) hs) U
  choose t ht using key
  obtain ⟨σ, hσ⟩ := exists_finset_le_comap_sup φ J (fun U => (t U).sup fun s : ι => s.1) ht
  exact ⟨σ.sup fun U => (t U).sup fun s : ι => s.1,
    isFiniteType_finset_sup σ _ fun U _ => (hsup (t U)).1,
    Finset.sup_le fun U _ => (hsup (t U)).2, hσ⟩

end DCAG.FiniteTypeIdealSheaf

end
