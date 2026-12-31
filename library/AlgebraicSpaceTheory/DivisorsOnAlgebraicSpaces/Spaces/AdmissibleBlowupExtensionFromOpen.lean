/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AdmissibleBlowupExtensionFromOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupExtension
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAnyCentre
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ClosedSubspaceExtension
public import SchemeTheory.Descent.FpqcHomSheafRefinement

/-!
# Extending an admissible blowup from a quasi-compact open subspace

Let `U` and `V` be quasi-compact open subspaces of a quasi-compact quasi-separated algebraic space
`X`.  Every `U ∩ V`-admissible blowup of `V` is the restriction to `V` of a `U`-admissible blowup of
`X` (Stacks 086D).

## Main results

* `AlgebraicGeometry.Space.exists_isAdmissibleBlowup_isPullback`: the extension of an admissible
  blowup.

## References

* [Stacks Project, Tag 086D](https://stacks.math.columbia.edu/tag/086D)
* [Stacks Project, Tag 0853](https://stacks.math.columbia.edu/tag/0853)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `U` and `V` be quasi-compact open subspaces of a quasi-compact quasi-separated algebraic
space `X`, and `b : V' ⟶ V` a `U ∩ V`-admissible blowup.  Then there is a `U`-admissible blowup
`f : X' ⟶ X` whose base change to `V` is `b`. -/
@[stacks 086D]
theorem exists_isAdmissibleBlowup_isPullback {X V' : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (U V : OpenSubspaces B S hS X.1)
    (hUqc : IsQuasiCompactSpace B S hS U.1.toFunctor)
    (hVqc : IsQuasiCompactSpace B S hS V.1.toFunctor)
    (b : V' ⟶ openSubspace B S hS X V)
    (hb : IsAdmissibleBlowup B S hS (openSubspaceRestrict B S hS X V U) b) :
    ∃ (X' : AlgebraicSpaces B S hS) (f : X' ⟶ X), IsAdmissibleBlowup B S hS U f ∧
      ∃ e : V' ⟶ X', IsPullback b e (openSubspaceι B S hS X V) f := by
  obtain ⟨W, hWfp, hWdisj, hWb⟩ := hb
  obtain ⟨Z, hZc, hZfp, hZdisj, hZW⟩ := exists_closedSubspace_extension_disjoint hXqc hXqs
    U.1 V.1 U.2 V.2 hUqc hVqc W.1 W.2 hWfp hWdisj
  obtain ⟨X', f, hf⟩ := exists_isBlowupAlong ⟨Z, hZc⟩
  obtain ⟨P, p, q, hsq, hp⟩ := hf.exists_restrictionToOpen V ⟨Z, hZc⟩
  have hWeq : closedSubspaceRestrict B S hS X V ⟨Z, hZc⟩ = W := Subtype.ext hZW
  rw [← hWeq] at hWb
  obtain ⟨e, he⟩ := hWb.exists_iso hp
  refine ⟨X', f, ⟨⟨Z, hZc⟩, hZfp, hZdisj, hf⟩, e.hom ≫ q, ?_⟩
  refine IsPullback.of_iso_pullback ⟨?_⟩ (e ≪≫ hsq.isoPullback) ?_ ?_
  · rw [← he, Category.assoc, Category.assoc, hsq.w]
  · rw [Iso.trans_hom, Category.assoc, hsq.isoPullback_hom_fst, he]
  · rw [Iso.trans_hom, Category.assoc, hsq.isoPullback_hom_snd]

end AlgebraicGeometry.Space

end
