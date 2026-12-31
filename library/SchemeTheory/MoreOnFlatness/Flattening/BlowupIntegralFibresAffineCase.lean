/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupIntegralFibresAffineCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.LimitsOfSchemes.IdealSheafFiniteType.Basic
public import SchemeTheory.MoreOnFlatness.Flattening.BlowupIntegralFibresGeometric
public import SchemeTheory.MoreOnFlatness.Flattening.BlowupIntegralFibresSituation

/-!
# Flattening for families with geometrically integral fibres: an affine base

## Main results

* `AlgebraicGeometry.FlatteningSituation.isSolvable_of_affine_of_basicOpen`: the flattening problem
  is solvable if `S` is affine, `U` is the open where a function is invertible, and the stalks of
  `F` at the generic points of the fibres over `U` are free of a fixed rank.

## References

* [Stacks Project, Tag 0810](https://stacks.math.columbia.edu/tag/0810)
* [Stacks Project, Tag 0811](https://stacks.math.columbia.edu/tag/0811)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- An ideal sheaf on an affine scheme is of finite type if its ideal of global sections is finitely
generated. -/
theorem isFiniteType_of_fg_ideal_top {S : Scheme.{u}} [IsAffine S] (ℐ : S.IdealSheafData)
    (h : (ℐ.ideal ⟨⊤, isAffineOpen_top S⟩).FG) : ℐ.IsFiniteType :=
  DCAG.IdealSheafFiniteType.fg_ideal_of_fg_cover ℐ
    (fun _ : Unit ↦ (⟨⊤, isAffineOpen_top S⟩ : S.affineOpens)) (by simp) fun _ ↦ h

namespace FlatteningSituation

/-- The condition for the strict transform on the base change to the blowup does not depend on the
construction of the blowup. -/
private theorem freeOnSurjectiveOpen_sheaf_of_blowUp {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    (I : S.IdealSheafData)
    (h : FreeOnSurjectiveOpen (pullback.snd f (DCAG.Blowup.blowUpToBase I))
      (DCAG.StrictTransform.sheaf f (DCAG.Blowup.blowUpToBase I)
        (DCAG.Blowup.exceptionalIdeal I) F)) :
    FreeOnSurjectiveOpen (pullback.snd f (blowUpToBase I))
      (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F) := by
  let e := DCAG.Blowup.blowUpPullbackIso f I
  refine h.map e.symm (blowUpIso I).symm ?_ ?_
  · refine (Iso.eq_inv_comp e).mpr ?_
    exact (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).mpr
      (DCAG.Blowup.blowUpPullbackIso_hom_blowUpPullbackToBlowUp f I))
  · exact ((Scheme.Modules.pullbackId _).app _).symm ≪≫
      (Scheme.Modules.pullbackCongr e.inv_hom_id.symm).app _ ≪≫
        ((Scheme.Modules.pullbackComp e.inv e.hom).app _).symm ≪≫
          (Scheme.Modules.pullback e.inv).mapIso (DCAG.Blowup.strictTransformSheafIso f I F)

/-- Let `S` be affine and `U` the open where `s` is invertible.  If the stalks of `F` at the points
over `U` whose closure contains their fibre are free of rank `r`, then the situation is solvable. -/
theorem isSolvable_of_affine_of_basicOpen (D : FlatteningSituation.{u}) [IsAffine D.S]
    (s : Γ(D.S, ⊤)) (hU : D.U = D.S.basicOpen s) (r : ℕ)
    (hrank : ∀ x : D.X, D.f.base x ∈ D.S.basicOpen s →
      D.f.base ⁻¹' {D.f.base x} ⊆ closure {x} →
      letI := DCAG.ModuleStalkSpecialization.stalkModule D.F x
      Nonempty (Module.Basis (Fin r) (D.X.presheaf.stalk x) (D.F.presheaf.stalk x))) :
    D.IsSolvable := by
  obtain ⟨I, hI, hIs, h⟩ := exists_idealSheafData_forall_blowUp_exists_free_of_rank D.f
    D.finitePresentation D.F s r (hU ▸ D.finitePresentation_restrict) hrank
  refine ⟨I, (finitePresentation_subschemeι_iff_isFiniteType I).mpr
    (isFiniteType_of_fg_ideal_top I hI), hIs ▸ hU ▸ disjoint_compl_right,
    (freeOnSurjectiveOpen_strictTransform_iff_sheaf D.f D.F I).mpr
      (freeOnSurjectiveOpen_sheaf_of_blowUp D.f D.F I
        ((freeOnSurjectiveOpen_iff _ _).mpr ⟨inferInstance, fun z ↦ ?_⟩))⟩
  obtain ⟨W, x, hx, hxz, ⟨e⟩⟩ := h z
  exact ⟨x, r, freeAtPointOfRank_of_restrict_iso_free _ hx r e, hxz⟩

end FlatteningSituation

end AlgebraicGeometry
