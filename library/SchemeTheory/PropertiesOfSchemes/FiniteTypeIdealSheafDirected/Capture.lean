/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeIdealSheafDirected/Capture.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.LimitsOfSchemes.IdealSheafFiniteType.Basic
public import SchemeTheory.MoreOnFlatness.BlowingUp.FiniteTypeIdealSheaf
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Operations
public import SchemeTheory.Schemes.QuasiCoherent.FiniteTypeIdealSheaf

/-!
# Ideal sheaves as unions of ideal sheaves of finite type

## Main results

* `DCAG.FiniteTypeIdealSheaf.exists_isFiniteType_le_forall_mem`: on a quasi-compact and
  quasi-separated scheme, finitely many sections of an ideal sheaf `K` over an affine open lie in an
  ideal sheaf of finite type contained in `K`.
* `DCAG.FiniteTypeIdealSheaf.iSup_isFiniteType_eq`: `K` is the supremum of the ideal sheaves of
  finite type contained in it.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01PG](https://stacks.math.columbia.edu/tag/01PG)
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.FiniteTypeIdealSheaf

variable {Y : Scheme.{u}}

/-- On a quasi-compact and quasi-separated scheme, finitely many sections of an ideal sheaf `K` over
an affine open lie in an ideal sheaf of finite type contained in `K`. -/
theorem exists_isFiniteType_le_forall_mem [CompactSpace Y] [QuasiSeparatedSpace Y]
    (K : Y.IdealSheafData) (U : Y.affineOpens) (s : Finset Γ(Y, U.1))
    (hs : ∀ x ∈ s, x ∈ K.ideal U) :
    ∃ J : Y.IdealSheafData, J.IsFiniteType ∧ J ≤ K ∧ ∀ x ∈ s, x ∈ J.ideal U := by
  classical
  obtain ⟨σ, hσ⟩ := (IsOpenCover.mk (iSup_affineOpens_eq_top Y)).exists_finite_of_compactSpace
  obtain ⟨J₀, hJ₀K, -, hJ₀fg, hJ₀s⟩ := DCAG.IdealSheafFiniteType.exists_le_fg_at_chart K
    (ι := Empty) (fun e ↦ e.elim) (fun e ↦ e.elim) U s hs
  obtain ⟨J, hJK, hJs, -, hJL⟩ := DCAG.IdealSheafFiniteType.exists_le_fg_of_list K U s
    σ.toList J₀ hJ₀K hJ₀s hJ₀fg
  exact ⟨J, DCAG.IdealSheafFiniteType.fg_ideal_of_fg_cover J
    (fun i : σ ↦ (i.1 : Y.affineOpens)) hσ.iSup_eq_top
    (fun i ↦ hJL _ (Finset.mem_toList.2 i.2)), hJK, hJs⟩

/-- On a quasi-compact and quasi-separated scheme, an ideal sheaf is the supremum of the ideal
sheaves of finite type contained in it ([Stacks, Tag 01PG] for ideals). -/
theorem iSup_isFiniteType_eq [CompactSpace Y] [QuasiSeparatedSpace Y] (K : Y.IdealSheafData) :
    (⨆ J : {J : Y.IdealSheafData // J.IsFiniteType ∧ J ≤ K}, J.1) = K := by
  refine le_antisymm (iSup_le fun J ↦ J.2.2) ?_
  refine (isSupOfFinitePresentation_of_qcqs K).ge.trans (iSup_le fun J ↦ ?_)
  exact le_iSup_of_le
    ⟨J.1, (finitePresentation_subschemeι_iff_isFiniteType J.1).mp J.2.1, J.2.2⟩ le_rfl

end DCAG.FiniteTypeIdealSheaf
