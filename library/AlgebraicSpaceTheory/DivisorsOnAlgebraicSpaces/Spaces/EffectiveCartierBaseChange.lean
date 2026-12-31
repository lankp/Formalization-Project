/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EffectiveCartierBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor

/-!
# Base change of a relative effective Cartier divisor

## Main results

* `AlgebraicGeometry.isEffectiveCartierDivisor_comap_of_isPullback`: the base change of an effective
  Cartier divisor that is flat over the base is an effective Cartier divisor (Stacks 056Q), for an
  arbitrary cartesian square.

## References

* [Stacks Project, Tag 056Q](https://stacks.math.columbia.edu/tag/056Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `I` be the ideal sheaf of an effective Cartier divisor on `X` that is flat over `Y`.  Then
the inverse image of `I` in a fibre product `W` of `X` and `Z` over `Y` is the ideal sheaf of an
effective Cartier divisor (Stacks 056Q). -/
theorem isEffectiveCartierDivisor_comap_of_isPullback
    {X Y Z W : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) {p : W ⟶ X} {q : W ⟶ Z}
    (hsq : IsPullback q p g f) (I : X.IdealSheafData)
    (hI : DCAG.Divisors.IsEffectiveCartierDivisor I)
    [Flat (I.subschemeι ≫ f)] :
    DCAG.Divisors.IsEffectiveCartierDivisor (I.comap p) := by
  have hJ : DCAG.Divisors.IsEffectiveCartierDivisor (I.comap (pullback.snd g f)) :=
    isEffectiveCartierDivisor_comap_pullback f g I hI
  have hcomap : (I.comap (pullback.snd g f)).comap hsq.isoPullback.hom = I.comap p := by
    rw [← Scheme.IdealSheafData.comap_comp, hsq.isoPullback_hom_snd]
  rw [← hcomap]
  exact DCAG.Divisors.isPullbackDefined_of_flat hsq.isoPullback.hom _ hJ

end AlgebraicGeometry

end
