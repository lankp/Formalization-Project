/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekAffineComparison/OpenImmersionRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekAffineComparison.OpenImmersion

/-!
# The upper shriek functor of an open immersion

Let `S` be a quasi-compact and quasi-separated scheme and `j : X ⟶ Y` a morphism of `FTS S` that is
an open immersion.  Then `j^!` is the restriction `D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)`.

## Main results

* `DCAG.Duality.upperShriekIsoRestrictOfOpenImmersion`: `j^! ≅ j^*`, [Stacks, Tag 0AU0].

## References

* [Stacks Project, Tag 0AU0](https://stacks.math.columbia.edu/tag/0AU0)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

variable {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] {X Y : AlgebraicGeometry.FTS S}
  (j : X ⟶ Y) [IsOpenImmersion j.left]

/-- **Stacks Project, Tag 0AU0.** Let `j : X ⟶ Y` be a morphism of `FTS S` that is an open
immersion.  Then `j^!`, for the compactification `Y` of `X`, is the restriction to `X`. -/
@[stacks 0AU0]
def upperShriekIsoRestrictOfOpenImmersion :
    schemeShriek j (openCompactification j) ≅ OpenImmersion.restrictedDerivedRestrict j.left :=
  upperShriekIsoDerivedPullbackOfOpenImmersion j ≪≫
    (restrictedDerivedRestrictIsoQuasiCoherentDerivedPullback j.left).symm

end DCAG.Duality

end
