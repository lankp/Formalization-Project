/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SerreAffinenessCriterion/VanishingCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.Serre
public import SchemeTheory.MorphismsOfSchemes.SerreAffinenessCriterion.ClosedSubschemeSections

/-!
# Serre's criterion for affine schemes

Let `X` be a quasi-compact scheme with `H¹(X, ℐ) = 0` for all quasi-coherent sheaves of ideals `ℐ`.
Then `X` is affine.

Every closed point `x` has a global function `r` with `x ∈ X_r` and `X_r` affine, and finitely many
functions whose `X_r` cover `X` generate the unit ideal.

## Main results

* `DCAG.SerreCriterion.isAffine_of_forall_isZero_hgroup_one_ideal`,
  `DCAG.SerreCriterion.isAffine_of_forall_isZero_H1_ideal`: **Serre's criterion**, for the
  cohomology groups and for the cohomology modules.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01XF
* [EGA II, 5.2.1]

## Tags

Serre's criterion, affine scheme
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.SerreCriterion

/-- **Serre's criterion.**  Let `X` be a quasi-compact scheme with `H¹(X, ℐ) = 0` for all
quasi-coherent sheaves of ideals `ℐ`.  Then `X` is affine. -/
theorem isAffine_of_forall_isZero_hgroup_one_ideal (X : Scheme.{u}) [CompactSpace X]
    (hH : ∀ I : Subobject (SheafOfModules.unit X.ringCatSheaf),
      (Subobject.underlying.obj I).IsQuasicoherent →
        IsZero (Hgroup X.ringCatSheaf ⊤ 1 (Subobject.underlying.obj I))) :
    IsAffine X := by
  have H₁ : ∀ x : X, IsClosed ({x} : Set X) →
      ∃ r : Γ(X, ⊤), x ∈ X.basicOpen r ∧ ∃ U : X.Opens, IsAffineOpen U ∧ X.basicOpen r ≤ U := by
    intro x hx
    obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ (U : X.Opens) :=
      Opens.mem_iSup.mp ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))
    obtain ⟨r, hxr, hrU⟩ := exists_basicOpen_mem_le hH (U : X.Opens) x hxU hx
    exact ⟨r, hxr, U, U.2, hrU⟩
  refine DCAG.SerreAffinenessCriterion.isAffine_of_forall_isClosed_singleton_of_span_eq_top X
    (fun x _ ↦ DCAG.SerreAffinenessCriterion.exists_isAffineOpen_basicOpen_mem_of_le X H₁ x)
    fun s _ hcov ↦ ?_
  let f : Option s → Γ(X, ⊤) := fun i ↦ i.elim 0 Subtype.val
  have hcover : ∀ x : X, ∃ i, x ∈ X.basicOpen (f i) := by
    intro x
    obtain ⟨r, hr⟩ := Opens.mem_iSup.mp (hcov.ge (Opens.mem_top x))
    obtain ⟨hrs, hxr⟩ := Opens.mem_iSup.mp hr
    exact ⟨some ⟨r, hrs⟩, hxr⟩
  have hf : Set.range f = insert 0 (s : Set Γ(X, ⊤)) := by
    ext r
    simp [f, Option.exists, eq_comm]
  have h := span_eq_top_of_forall_mem_basicOpen hH f hcover
  rwa [hf, Ideal.span_insert_zero] at h

/-- **Serre's criterion**, for the cohomology as a module over the global functions. -/
@[stacks 01XF]
theorem isAffine_of_forall_isZero_H1_ideal (X : Scheme.{u}) [CompactSpace X]
    (hH₁ : ∀ I : Subobject (SheafOfModules.unit X.ringCatSheaf),
      (Subobject.underlying.obj I).IsQuasicoherent →
        IsZero (((_root_.SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).rightDerived 1).obj
          (Subobject.underlying.obj I))) :
    IsAffine X :=
  isAffine_of_forall_isZero_hgroup_one_ideal X fun I hI ↦
    (DCAG.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
      X.ringCatSheaf ⊤ 1 _).1 (hH₁ I hI)

end DCAG.SerreCriterion
