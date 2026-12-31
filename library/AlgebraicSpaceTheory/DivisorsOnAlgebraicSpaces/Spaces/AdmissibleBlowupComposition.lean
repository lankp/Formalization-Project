/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AdmissibleBlowupComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupCompositeCentre

/-!
# The composition of admissible blowups of an algebraic space

Let `X` be a quasi-compact quasi-separated algebraic space and `U ⊆ X` an open subspace.  If
`b : X' ⟶ X` is a `U`-admissible blowup and `c : X'' ⟶ X'` is a `b⁻¹(U)`-admissible blowup, then
`c ≫ b` is a `U`-admissible blowup.

## Main results

* `AlgebraicGeometry.Space.isAdmissibleBlowup_comp_of_isQuasiCompactSpace`: the composition of
  admissible blowups is an admissible blowup.

## References

* [Stacks Project, Tag 086C](https://stacks.math.columbia.edu/tag/086C)
* [Stacks Project, Tag 0860](https://stacks.math.columbia.edu/tag/0860)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X X' X'' : AlgebraicSpaces B S hS}

/-- Let `X` be a quasi-compact quasi-separated algebraic space and `U ⊆ X` an open subspace.  Let
`b : X' ⟶ X` be a `U`-admissible blowup and `c : X'' ⟶ X'` a `b⁻¹(U)`-admissible blowup.  Then
`c ≫ b` is a `U`-admissible blowup.  The source also assumes that `U` is quasi-compact. -/
@[stacks 086C]
theorem isAdmissibleBlowup_comp_of_isQuasiCompactSpace (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (U : OpenSubspaces B S hS X.1) {b : X' ⟶ X} {c : X'' ⟶ X'}
    (hb : IsAdmissibleBlowup B S hS U b)
    (hc : IsAdmissibleBlowup B S hS
      ⟨U.1.preimage b.hom, isOpenSubspace_preimage B S hS b.hom U.1 X.2 X'.2 U.2⟩ c) :
    IsAdmissibleBlowup B S hS U (c ≫ b) := by
  obtain ⟨Z, hZfp, hZdisj, hbZ⟩ := hb
  obtain ⟨Z', hZ'fp, hZ'disj, hcZ'⟩ := hc
  obtain ⟨Y, hYfp, hYcomp, hYb⟩ := exists_isCompositeCentre_isBlowupAlong hbZ hZfp hcZ' hZ'fp
    (hasSecondCentre hXqc hXqs hZfp hbZ)
  have hY : subspacePointSet B S hS X.1 Y.1 =
      subspacePointSet B S hS X.1 Z.1 ∪
        pointsMap B S hS X'.1 b.hom '' subspacePointSet B S hS X'.1 Z'.1 := hYcomp
  refine isAdmissibleBlowup_of_isBlowupAlong hYfp ?_ hYb
  rw [hY]
  refine Set.disjoint_union_right.2 ⟨hZdisj, Set.disjoint_left.2 ?_⟩
  rintro v hv ⟨w, hwZ', rfl⟩
  refine Set.disjoint_left.1 hZ'disj ?_ hwZ'
  rwa [subspacePointSet_preimage]

end AlgebraicGeometry.Space

end
