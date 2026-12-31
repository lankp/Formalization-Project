/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupAnyCentre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSite
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceExistence
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAffineChartRees
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAffineChartReesUnconditional
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupComposite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartIdealSheafPreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# Blowups of an algebraic space

The blowup of an algebraic space in a closed subspace exists; the inverse image of an effective
Cartier divisor under a blowup is an effective Cartier divisor; and a blowup in the inverse image of
`Y`, followed by the blowup in `Z`, is the blowup in `Z + Y`.

## Main results

* `AlgebraicGeometry.Space.exists_isBlowupAlong`: the blowup in a closed subspace exists (Stacks
  085U).
* `AlgebraicGeometry.Space.IsBlowupAlong.isPullbackDefined_of_isEffectiveCartierDivisor`: the
  inverse image of an effective Cartier divisor (Stacks 085X).
* `AlgebraicGeometry.Space.IsBlowupAlong.comp_sumClosedSubspaces`: the composition of two blowups
  (Stacks 085Y).

## References

* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
* [Stacks Project, Tag 085U](https://stacks.math.columbia.edu/tag/085U)
* [Stacks Project, Tag 085X](https://stacks.math.columbia.edu/tag/085X)
* [Stacks Project, Tag 085Y](https://stacks.math.columbia.edu/tag/085Y)
* [Stacks Project, Tag 083U](https://stacks.math.columbia.edu/tag/083U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X X' X'' : AlgebraicSpaces B S hS}

/-- The blowup of an algebraic space in a closed subspace exists (Stacks 085U). -/
theorem exists_isBlowupAlong (Z : ClosedSubspaces B S hS X.1) :
    ∃ (X' : AlgebraicSpaces B S hS) (b : X' ⟶ X), IsBlowupAlong B S hS Z b := by
  let P := presentationOfIsAlgebraicSpace B S hS X.obj X.property
  exact ⟨_, _, isBlowupAlong_blowUpAlongHom' Z P
    (contains_relativeProj_reesChartSituation _ _ P)
    (contains_relativeProj_reesRelationSituation _ _ P)
    (contains_relativeProj_reesDoubleSituation _ _ P)⟩

namespace IsBlowupAlong

/-- Let `b : X' ⟶ X` be a blowup and `D` an effective Cartier divisor on `X`.  Then `b⁻¹(D)` is an
effective Cartier divisor on `X'` (Stacks 085X). -/
theorem isPullbackDefined_of_isEffectiveCartierDivisor {Z : ClosedSubspaces B S hS X.1}
    {b : X' ⟶ X} (hb : IsBlowupAlong B S hS Z b) (D : ClosedSubspaces B S hS X.1)
    (hD : IsEffectiveCartierDivisor B S hS X D) :
    IsPullbackDefined B S hS b D := by
  let P := presentationOfIsAlgebraicSpace B S hS X.obj X.property
  exact isPullbackDefined_of_isBlowupAlong Z P
    (contains_relativeProj_reesChartSituation _ _ P)
    (contains_relativeProj_reesRelationSituation _ _ P)
    (contains_relativeProj_reesDoubleSituation _ _ P) hb D hD

/-- Let `b : X' ⟶ X` be the blowup of `X` in `Z`, and `b' : X'' ⟶ X'` the blowup of `X'` in
`b⁻¹(Y)`.  Then `b' ≫ b` is the blowup of `X` in `Z + Y` (Stacks 085Y). -/
theorem comp_sumClosedSubspaces {Z Y : ClosedSubspaces B S hS X.1} {b : X' ⟶ X}
    (hb : IsBlowupAlong B S hS Z b) {b' : X'' ⟶ X'}
    (hb' : IsBlowupAlong B S hS (preimageClosedSubspace b Y) b') :
    IsBlowupAlong B S hS (sumClosedSubspaces B S hS X Z Y) (b' ≫ b) :=
  isBlowupAlong_comp_of_isBlowupAlong hb hb'
    (hb'.isPullbackDefined_of_isEffectiveCartierDivisor (preimageClosedSubspace b Z)
      hb.isPullbackDefined)

end IsBlowupAlong

end AlgebraicGeometry.Space

end
