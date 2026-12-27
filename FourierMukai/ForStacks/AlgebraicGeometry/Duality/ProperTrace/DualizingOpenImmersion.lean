/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Defs
public import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DualizingComplexScheme
import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImageFTS.OpenImmersionComposition
import StacksFrontier.AlgebraicGeometry.Duality.UpperShriekDualizingComplexOfCharts

/-!
# The restriction of a dualizing complex to an open subscheme

## Main results

* `Stacks.Duality.isDualizingComplex_pullbackQCoh_of_isOpenImmersion`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (2).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0AA3, 0AU0.
-/

public section

open AlgebraicGeometry CategoryTheory

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace Stacks.Duality

/-- The restriction of a dualizing complex along an open immersion `p` is a dualizing complex: it is
$p^!\omega$ ([Stacks, Tag 0AU0], AxiomMath's `Stacks.Duality.upperShriekOpenIso`), which is a
dualizing complex by [Stacks, Tag 0AA3]. -/
theorem isDualizingComplex_pullbackQCoh_of_isOpenImmersion {W W' : Scheme.{u}} [IsNoetherian W]
    [IsNoetherian W'] (p : W' ⟶ W) [IsOpenImmersion p] {ω : quasiCoherentDerivedCategory W}
    (hω : IsDualizingComplex ω.obj) : IsDualizingComplex ((pullbackQCoh p).obj ω).obj := by
  have : IsOpenImmersion (ftsHomToBase p).left := ‹IsOpenImmersion p›
  exact isDualizingComplex_of_iso ((ObjectProperty.ι _).mapIso
    ((upperShriekOpenIso (ftsHomToBase p)).app ω))
      (isDualizingComplex_upperShriek_obj (ftsHomToBase p) _ ω hω)

end Stacks.Duality
