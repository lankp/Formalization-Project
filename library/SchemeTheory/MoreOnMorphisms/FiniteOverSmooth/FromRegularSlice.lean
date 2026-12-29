/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/FromRegularSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.ConnectedOpenSpreadOut
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.SpreadOutImplications
public import SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.RegularSliceThroughPoint

/-!
# The Stacks 057K chain with Tag 0570 discharged

The chain `055P`, `055R` → `057I` → `055W` → `057J` → `057K` is available in the library with
three statements carried as explicit hypotheses: Tags `0570`, `055P` and `055R`. Tag `0570` is
now proved, in
`SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.RegularSliceThroughPoint`, so it
can be supplied rather than assumed. This module does that, and propagates the result up the
chain, so that each link carries only Tags `055P` and `055R`, or Tag `057I`, of which those two
are the only missing inputs.

## Main results

Everything here lives in the `AlgebraicGeometry` namespace.

* `LocallyFiniteOverSmooth` writes down the statement of Tag `057K` as a `Prop`, in the same style
  as the
  statements of its inputs in
  `SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ConditionalStatements`.
* `geometricallyConnectedFibreSpreads_of_multisectionHasConnectedNeighborhood` and
  `exists_elementaryEtaleNeighborhood_open_geometricallyConnected_of_statement057I`
  are Tag `055W` conditional on Tag `057I` alone.
* `statement055W_of_statement055P_statement055R` is Tag `055W` conditional on Tags `055P` and
  `055R` alone.
* `statement057J_of_statement055P_statement055R` and
  `statement057K_of_statement055P_statement055R` are Tags `057J` and `057K` conditional on
  Tags `055P` and `055R` alone.

## Implementation notes

Nothing here is tagged: every statement still carries a hypothesis that the corresponding Stacks
statement does not have. Tag `055R` is in turn available granted Tag `0559`, which is the single
remaining input of the whole chain; that reduction is in
`SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.FromGenericFibreIrreducibility`.

## References

* [Stacks Project, Tag 057K](https://stacks.math.columbia.edu/tag/057K)
* [Stacks Project, Tag 057J](https://stacks.math.columbia.edu/tag/057J)
* [Stacks Project, Tag 055W](https://stacks.math.columbia.edu/tag/055W)
* [Stacks Project, Tag 057I](https://stacks.math.columbia.edu/tag/057I)
* [Stacks Project, Tag 0570](https://stacks.math.columbia.edu/tag/0570)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 057K.** A morphism locally of finite type is, in elementary étale
neighbourhoods of a point and of its image, finite over a smooth morphism of relative dimension
the dimension of the fibre at that point, with geometrically integral fibres and purely
transcendental residue field extension; and the finite morphism is of finite presentation as
soon as the original one is. -/
abbrev LocallyFiniteOverSmooth : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (x : X),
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
        (LocallyOfFinitePresentation f → FinitePresentation π)

/-- **Stacks Project, Tag 057K** follows from Tag 055W. This is
`AlgebraicGeometry.exists_finite_over_smooth_geometricallyIntegral_of_geometricallyConnectedFibreSpreads` in the
shape `AlgebraicGeometry.LocallyFiniteOverSmooth`. -/
theorem locallyFiniteOverSmooth_of_geometricallyConnectedFibreSpreads
    (h055W : GeometricallyConnectedFibreSpreads.{u}) : LocallyFiniteOverSmooth.{u} :=
  fun f _ x ↦ exists_finite_over_smooth_geometricallyIntegral_of_geometricallyConnectedFibreSpreads
    h055W f x

/-- **Stacks Project, Tag 055W**, conditional on Tag 057I alone: Tag 0570, the other input of
the proof of Tag 055W, is available. -/
theorem geometricallyConnectedFibreSpreads_of_multisectionHasConnectedNeighborhood
    (h057I : MultisectionHasConnectedNeighborhood.{u}) : GeometricallyConnectedFibreSpreads.{u} :=
  geometricallyConnectedFibreSpreads_of_cohenMacaulayPointHasSlice
    DCAG.AlgebraicGeometry.cohenMacaulayPointHasSlice h057I

end AlgebraicGeometry

end
