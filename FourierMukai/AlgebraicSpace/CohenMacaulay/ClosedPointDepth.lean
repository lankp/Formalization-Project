/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.CohenMacaulay.Equidimensional

/-!
# Equidimensional Cohen–Macaulay algebraic spaces and the depths at closed points

A nonempty decent algebraic space $X$ locally of finite type over a field is Cohen–Macaulay and
equidimensional if and only if $\operatorname{depth}_z(X) = \dim X$ for every closed point $z$ of
$|X|$.

## Main results

* `FourierMukai.AlgebraicSpace.localRingDimension_eq_dimensionAtPoint_of_isClosedPt`: at a closed
  point the dimension of the local ring is the dimension of the space at the point.
* `FourierMukai.AlgebraicSpace.isCohenMacaulay_and_isEquidimensional_iff`: the characterization.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Proposition 6.15, proof.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space TopologicalSpace

universe u

namespace FourierMukai.AlgebraicSpace

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}
  {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  {f : X ⟶ fieldSpace hS hk σ}

/-- At a closed point of a decent algebraic space locally of finite type over a field, the dimension
of the local ring is the dimension of the space at the point ([Lan26k, Lemma 2.4 (2)]). -/
theorem localRingDimension_eq_dimensionAtPoint_of_isClosedPt (hX : IsDecentSpace B S hS X.1)
    (hf : IsLocallyOfFiniteType B S hS f.hom) {z : Pts X} (hz : IsClosedPt z) :
    localRingDimension B S hS z = dimensionAtPoint B S hS X.1 X.2 z := by
  obtain ⟨U, a, hU, ha, y, hy⟩ := exists_affine_etale_chart_at_point B S hS X.1 X.2 z
  have hu : ChartPoint B S hS U a _ z := hy ▸ chartPoint_pointsToScheme B S hS U a y
  rw [localRingDimension_eq_of_chartPoint B S hS X.2 U a ha _ z hu]
  exact (isClosed_and_ringKrullDim_stalk_eq_dimensionAtPoint hX hf ha hu hz).2

/-- **A characterization by the depths at closed points** ([Lan26k, Proposition 6.15, proof]).  A
nonempty decent algebraic space `X` locally of finite type over a field is Cohen–Macaulay and
equidimensional if and only if $\operatorname{depth}_z(X) = \dim X$ for every closed point `z`. -/
theorem isCohenMacaulay_and_isEquidimensional_iff [Nonempty (Pts X)]
    (hX : IsDecentSpace B S hS X.1) (hf : IsLocallyOfFiniteType B S hS f.hom) :
    (IsCohenMacaulay X ∧ IsEquidimensional X) ↔
      ∀ z : Pts X, IsClosedPt z → AlgebraicGeometry.Space.localRingDepth B S hS z =
        dimension B S hS X.1 X.2 := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ ?_⟩
  · rw [show AlgebraicGeometry.Space.localRingDepth B S hS z = localRingDimension B S hS z from h.1
    z,
      localRingDimension_eq_dimensionAtPoint_of_isClosedPt hX hf hz, h.2 z]
  have hN := hasEtaleLocalProperty_isLocallyNoetherian hf
  have hle (z : Pts X) (hz : IsClosedPt z) :
      localRingDimension B S hS z = AlgebraicGeometry.Space.localRingDepth B S hS z :=
    le_antisymm (WithBot.coe_le_coe.1 <| calc
        (localRingDimension B S hS z : WithBot ℕ∞)
          = dimensionAtPoint B S hS X.1 X.2 z :=
            localRingDimension_eq_dimensionAtPoint_of_isClosedPt hX hf hz
        _ ≤ dimension B S hS X.1 X.2 := le_iSup (dimensionAtPoint B S hS X.1 X.2) z
        _ = AlgebraicGeometry.Space.localRingDepth B S hS z := (h z hz).symm)
      (localRingDepth_le_localRingDimension X.2 hN z)
  have := jacobsonSpace_pts hX hf
  obtain ⟨y, -, hy⟩ := nonempty_inter_closedPoints (X := Pts X) Set.univ_nonempty
    isOpen_univ.isLocallyClosed
  refine ⟨(isCohenMacaulay_iff_forall_isClosedPt hX hf).2 fun z hz ↦ (hle z hz).symm,
    (dimension_eq_and_isEquidimensional hX hf (e := AlgebraicGeometry.Space.localRingDepth B S hS y)
      fun z hz ↦ ?_).2⟩
  rw [hle z hz]
  exact WithBot.coe_injective ((h z hz).trans (h y hy).symm)

end FourierMukai.AlgebraicSpace
