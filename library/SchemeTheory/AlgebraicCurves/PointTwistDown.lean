/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/PointTwistDown.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import SchemeTheory.AlgebraicCurves.LinearSeriesMorphism
public import SchemeTheory.Divisors.EffectiveCartier.SumSequence
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.PropertiesOfSchemes.JacobsonPuncturedSpectrum.Basic
public import SchemeTheory.Varieties.Curve.NonpositiveDegreeSection
public import SchemeTheory.Varieties.CurveLocalRing.Smooth
public import SchemeTheory.Varieties.LiftInvertible.DisjointCover
public import SchemeTheory.Varieties.ProperSectionsGeom.Basic

/-!
# A section that does not vanish at a point

Let $i \colon Z \to X$ be a morphism of schemes and $s$ a global section of an
$\mathcal{O}_X$-module $\mathcal{L}$ that does not vanish at a point of the image of $i$.  Then
the image of $s$ in $H^0(X, i_*i^*\mathcal{L})$ is not zero.  For a rational point $i$ of a curve
this is the step that lowers $\dim H^0$ by one.

## Main results

* `AlgebraicGeometry.app_top_unit_ne_zero_of_mem_nonvanishingLocus`: the image of $s$ under
  $\mathcal{L} \to i_*i^*\mathcal{L}$ is not zero.

## References

* [Stacks Project, Tag 0B8Z](https://stacks.math.columbia.edu/tag/0B8Z)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public section

open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

/-- Let $i \colon Z \to X$ be a morphism and $s$ a global section of an $\mathcal{O}_X$-module
$\mathcal{L}$ that does not vanish at $i(z)$.  Then the image of $s$ under $\mathcal{L} \to
i_*i^*\mathcal{L}$ is not zero. -/
theorem app_top_unit_ne_zero_of_mem_nonvanishingLocus {X Z : Scheme.{u}} (i : Z ⟶ X)
    (L : X.Modules) (s : Γ(L, ⊤)) (z : Z)
    (hz : i.base z ∈ DCAG.Ample.nonvanishingLocus L s) :
    (Scheme.Modules.Hom.app
      ((modulePullbackPushforwardAdjunction i.toLRSHom.toShHom).unit.app L) ⊤) s ≠ 0 := by
  intro hs
  refine DCAG.Ample.Γgerm_ne_zero_of_mem_nonvanishingLocus
    ((DCAG.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff i L s z).2 hz) ?_
  rw [show DCAG.NonvanishingPullback.pullbackGlobalSection i L s = 0 from hs, map_zero]

end AlgebraicGeometry

end
