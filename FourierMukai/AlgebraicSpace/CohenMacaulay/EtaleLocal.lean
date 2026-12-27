/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.CohenMacaulay.ClosedPoints
public import StacksFrontier.AlgebraicGeometry.Spaces.DimensionEtaleInvariance
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.SchemeTheoreticImage

/-!
# The Cohen–Macaulay property is étale local

For an étale morphism $f \colon X \to Y$ of locally Noetherian algebraic spaces and $x \in |X|$, the
depth and the dimension of the local ring at $x$ are those at $f(x)$, so $X$ is Cohen–Macaulay at
$x$ if and only if $Y$ is Cohen–Macaulay at $f(x)$.

## Main results

* `FourierMukai.AlgebraicSpace.localRingDepth_ptsMap_of_isEtale`: the depth.
* `FourierMukai.AlgebraicSpace.isCohenMacaulayAt_ptsMap_iff_of_isEtale`: the property at a point.
* `FourierMukai.AlgebraicSpace.IsCohenMacaulay.of_isEtale`: the source of an étale morphism to a
  Cohen–Macaulay space is Cohen–Macaulay.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Definition 6.1, Remark 6.2.
* [Stacks] The Stacks Project, Tag 0A4H.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  {f : X ⟶ Y}

/-- An étale morphism preserves the depth of the local ring at a point. -/
theorem localRingDepth_ptsMap_of_isEtale
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (hf : Space.IsEtale B S hS f.hom) (x : Pts X) :
    AlgebraicGeometry.Space.localRingDepth B S hS (ptsMap f x) =
      AlgebraicGeometry.Space.localRingDepth B S hS x := by
  obtain ⟨U, a, ha, p, hp⟩ := exists_etale_chart_at_point B S hS X.1 X.2 x
  have hU : ChartPoint B S hS U a (schemePoint B S hS U p) x := ⟨p, rfl, hp⟩
  have hU' : ChartPoint B S hS U (a ≫ f.hom) (schemePoint B S hS U p) (ptsMap f x) :=
    ⟨p, rfl, by rw [pointsMap_comp_apply, hp]⟩
  rw [localRingDepth_eq_of_chartPoint Y.2 hY (hf U a ha) hU',
    localRingDepth_eq_of_chartPoint X.2 (hasEtaleLocalProperty_of_isEtale B S hS X.2 Y.2 hf hY) ha
      hU]

/-- An algebraic space étale over `Y` is Cohen–Macaulay at `x` if and only if `Y` is Cohen–Macaulay
at the image of `x`. -/
theorem isCohenMacaulayAt_ptsMap_iff_of_isEtale
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (hf : Space.IsEtale B S hS f.hom) (x : Pts X) :
    IsCohenMacaulayAt Y (ptsMap f x) ↔ IsCohenMacaulayAt X x := by
  rw [isCohenMacaulayAt_iff, isCohenMacaulayAt_iff, localRingDepth_ptsMap_of_isEtale hY hf,
    localRingDimension_pointsMap_of_etale B S hS X.2 Y.2 f.hom hf]

/-- An algebraic space étale over a locally Noetherian Cohen–Macaulay space is Cohen–Macaulay. -/
theorem IsCohenMacaulay.of_isEtale (h : IsCohenMacaulay Y)
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (hf : Space.IsEtale B S hS f.hom) : IsCohenMacaulay X :=
  fun x ↦ (isCohenMacaulayAt_ptsMap_iff_of_isEtale hY hf x).1 (h _)

end FourierMukai.AlgebraicSpace
