/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/SpreadOutImplications.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.EtaleLocalStructure
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.NormalMorphismIrreducibleOpen

/-!
# The 057K chain above Tag 055W

Tag 057J is proved in this directory from Tag 055W, and Tag 057K from Tag 057J. This file ties
the two together, so that the only input the chain still lacks is Tag 055W itself: once that is
available, Tag 057K is one application of
`AlgebraicGeometry.exists_finite_over_smooth_geometricallyIntegral_of_geometricallyConnectedFibreSpreads`.

## Main results

* `AlgebraicGeometry.geometricallyIrreducibleFibreSpreads_of_geometricallyConnectedFibreSpreads`:
  Tag 055W implies Tag 057J. This also
  records that the conditional Tag 057J proved here has exactly the binders of
  `AlgebraicGeometry.GeometricallyIrreducibleFibreSpreads`.
* `AlgebraicGeometry.exists_finite_over_smooth_geometricallyIntegral_of_geometricallyConnectedFibreSpreads`: Tag 057K,
  with Tag 055W as its only hypothesis.

## Implementation notes

Both results are applications; the mathematics is in
`AlgebraicGeometry.exists_elementaryEtaleNeighborhood_open_geometricallyIntegral_of_geometricallyConnectedFibreSpreads`
and in `AlgebraicGeometry.exists_finite_over_smooth_of_locallyOfFiniteType`. The point of stating
them is that they are type-checked, so the chain is known to compose.

## References

* [Stacks Project, Tag 057K](https://stacks.math.columbia.edu/tag/057K)
* [Stacks Project, Tag 057J](https://stacks.math.columbia.edu/tag/057J)
* [Stacks Project, Tag 055W](https://stacks.math.columbia.edu/tag/055W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 057J** follows from Tag 055W. -/
theorem geometricallyIrreducibleFibreSpreads_of_geometricallyConnectedFibreSpreads
    (h055W : GeometricallyConnectedFibreSpreads.{u}) : GeometricallyIrreducibleFibreSpreads.{u} :=
  fun h s T hfp hnormal ↦
    exists_elementaryEtaleNeighborhood_open_geometricallyIntegral_of_geometricallyConnectedFibreSpreads
      h055W h s T hfp hnormal

/-- **Stacks Project, Tag 057K**, conditional on Tag 055W alone. -/
theorem exists_finite_over_smooth_geometricallyIntegral_of_geometricallyConnectedFibreSpreads
    (h055W : GeometricallyConnectedFibreSpreads.{u}) {X S : Scheme.{u}} (f : X ⟶ S)
      [LocallyOfFiniteType f] (x : X) :
    ∃ (n : ℕ) (_ : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = n)
      (U : EtaleNeighborhood X x) (V : EtaleNeighborhood S (f x))
      (Y : Scheme.{u}) (h : Y ⟶ V.scheme) (π : U.scheme ⟶ Y),
      U.IsElementary ∧ V.IsElementary ∧ (U.toBase ≫ f = π ≫ h ≫ V.toBase) ∧
        SmoothOfRelativeDimension n h ∧
        (∀ s' : V.scheme, GeometricallyIntegral (h.fiberToSpecResidueField s')) ∧
        IsFinite π ∧ (∀ z : U.scheme, π z = π U.point ↔ z = U.point) ∧
        (∃ heq : h (π U.point) = V.point,
          letI : Algebra (V.scheme.residueField V.point) (Y.residueField (π U.point)) :=
            ((V.scheme.residueFieldCongr heq).inv ≫ h.residueFieldMap (π U.point)).hom.toAlgebra
          PurelyTranscendental (V.scheme.residueField V.point)
            (Y.residueField (π U.point))) ∧
        (LocallyOfFinitePresentation f → FinitePresentation π) :=
  exists_finite_over_smooth_geometricallyIntegral_of_geometricallyIrreducibleFibreSpreads
    (geometricallyIrreducibleFibreSpreads_of_geometricallyConnectedFibreSpreads h055W) f x

end AlgebraicGeometry

end
