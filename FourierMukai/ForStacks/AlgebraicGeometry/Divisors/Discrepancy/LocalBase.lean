/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.FlatPreimmersion
public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.DualizingComplexLocalRing
public import StacksFrontier.AlgebraicGeometry.LocalSchemesFpqcCover.Basic
import FourierMukai.AlgebraicSpace.Birational.SchemeBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.GenericFibreStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.LocalizationBaseChange

/-!
# Discrepancies over a local ring

A discrepancy of a proper birational morphism $h \colon Y \to W$ at a point `y` of `Y` is one of the
base change of `h` to $\operatorname{Spec}(\mathcal{O}_{W,h(y)})$, at a point over the closed point.

## Main results

* `AlgebraicGeometry.exists_discrepancy_fromSpecStalk_eq`.

## References

* [Kol13] J. Kollár, *Singularities of the minimal model program*, 2.10.

## Tags

discrepancy, local ring
-/

public section

open CategoryTheory CategoryTheory.Limits Order IsLocalRing
open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian Y] [IsNormal Y]
  {ω : quasiCoherentDerivedCategory W} {Δ : AlgebraicCycle W ℚ}

/-- The spectrum of a local ring of a normal scheme is normal. -/
instance instIsNormalSpecStalk (w : W) : IsNormal (Spec (W.presheaf.stalk w)) :=
  isNormal_of_flat_preimmersion (W.fromSpecStalk w)

/-- **Discrepancies over a local ring.**  Let $h \colon Y \to W$ be proper and birational, `y` a
point of `Y` and $h'$ the base change of `h` to $\operatorname{Spec}(\mathcal{O}_{W,h(y)})$.  Then
$h'$ is proper and birational with normal Noetherian source $Y'$, which has a point $y'$ over `y`
and over the closed point, with $\mathcal{O}_{Y',y'} = \mathcal{O}_{Y,y}$, and the discrepancy at
$y'$ of the pullback of $\Delta$ is the discrepancy of $\Delta$ at `y`. -/
theorem exists_discrepancy_fromSpecStalk_eq (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) (y : Y) :
    ∃ (Y' : Scheme.{u}) (_ : IsNoetherian Y') (_ : IsNormal Y') (p' : Y' ⟶ Y)
      (h' : Y' ⟶ Spec (W.presheaf.stalk (h y))) (_ : IsProper h') (hh' : IsBirational h')
      (_ : IsPullback p' h' h (W.fromSpecStalk (h y))) (y' : Y'),
      p' y' = y ∧ h' y' = closedPoint (W.presheaf.stalk (h y)) ∧ IsIso (p'.stalkMap y') ∧
      ∀ (Δ' : AlgebraicCycle (Spec (W.presheaf.stalk (h y))) ℚ)
        (h₁ : ∀ x, Δ' x = Δ (W.fromSpecStalk (h y) x)),
        discrepancy h' hh' (isDualizingComplex_pullbackQCoh_fromSpecStalk (h y) hω)
          (s.pullback (W.fromSpecStalk (h y)))
          (isRatCartier_logCanonicalDivisor_pullback _ hω _ s h₁ hΔ) y' =
            discrepancy h hh hω s hΔ y := by
  let p := W.fromSpecStalk (h y)
  let Y' := pullback h p
  let p' : Y' ⟶ Y := pullback.fst h p
  let h' : Y' ⟶ Spec (W.presheaf.stalk (h y)) := pullback.snd h p
  have sq : IsPullback p' h' h p := IsPullback.of_hasPullback h p
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian h'
  have : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace h'
  have : IsNoetherian Y' := {}
  have : IsNormal Y' := isNormal_of_flat_preimmersion p'
  have hh' : IsBirational h' := (hh.of_isPullback_of_flat sq).2
  obtain ⟨y', hy, hy'⟩ := Scheme.Pullback.exists_preimage_pullback (f := h) (g := p) y
    (closedPoint (W.presheaf.stalk (h y))) W.fromSpecStalk_closedPoint.symm
  refine ⟨Y', ‹_›, ‹_›, p', h', inferInstance, hh', sq, y', hy, hy',
    isIso_stalkMap_of_flat_of_isPreimmersion p' y', fun Δ' h₁ ↦ ?_⟩
  exact (discrepancy_of_isPullback sq hh hh' hω _ s h₁ hΔ y').trans (congrArg _ hy)

end AlgebraicGeometry
