/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartBaseChangeVanishingChartRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.HomDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartBaseChangeComparisonBijective

/-!
# The chart vanishing criterion with the chart of the source in its own spelling

`AlgebraicGeometry.Space.val_app_eq_zero_iff_lTensor_chartSpace` states the vanishing criterion
for the base change of a map of quasi-coherent modules over a diagram of affine étale charts
entirely in the *chart-space* spelling: the extension of scalars on its right-hand side is the
one attached to the diagram of identity charts of the two chart spaces.  This file moves two of
the three components of that right-hand side back to the chart diagram itself — the algebra
structure, and the ring of the chart of the source — leaving only the base ring of the tensor
product in the chart-space spelling.

## Implementation notes

**What the three identifications cost.**  Each of the three identifications turning the
chart-space right-hand side into `𝒪_X(d.U) ⊗_{𝒪_Y(d.V)} u(d.V)` holds by `rfl`, but performing
them simultaneously under a `LinearMap.lTensor` exceeds the heartbeat limit.  Performed one per
declaration, as here, they separate cleanly into two cheap ones and one expensive one:

* the two `AlgebraicGeometry.Space.chartDiagramAlgebra` instances are the same term — the
  vertical morphism of `AlgebraicGeometry.Space.chartSpaceIdChartDiagram` is literally the
  vertical morphism of the given diagram, and
  `AlgebraicGeometry.Space.chartDiagramPullback` depends on the diagram only through it — and
  substituting one for the other costs nothing;
* the ring of the identity chart of the chart space of `d.U` is the ring of `d.U`, and
  substituting it for the *left* tensor factor costs nothing;
* the ring of the identity chart of the chart space of `d.V` is the ring of `d.V`, and
  substituting it for the *base ring of the tensor product* does not terminate inside the
  limit.  That conversion has to unfold the base ring inside `TensorProduct`, whose carrier is
  a quotient by a relation mentioning the scalar action of that very ring, and the two spellings
  of the map on sections — the sections of the chart restriction over the identity chart, and
  the sections over the chart — are forced to change with it, because the map determines the
  ring it is linear over.

So the base ring of the tensor product is left in the chart-space spelling, and the two cheap
conversions are made.  Nothing is lost: the base ring carries no geometric input.  The
hypotheses a ring-level consumer must supply about it — flatness of the sections of the target
module over the ring of the affine base, the scalar towers, and the vanishing of a base change —
are statements about `Γ(S, ⊤)` and about the modules, each of which is one further cheap
identification away from its chart spelling
(`AlgebraicGeometry.Space.etaleModulePullback_chartToSpace_obj_val_obj_idEtaleChart`).  What the
conversions here buy is the component that *does* carry geometric input: the left tensor factor
`𝒪_X(d.U)`, the ring of functions of the affine chart of the source, which is where the ideal of
Stacks 083K is seen to act by zero.

**The chart bijectivity is not needed for any of this.**  A second route to the statement in
the spelling of the chart diagram goes through bijectivity of
`AlgebraicGeometry.Space.modulePullbackChartBaseChange` at a quasi-coherent module over an affine
chart diagram.  The identifications here reach the same conclusion, for the two components that
matter, without it.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 083K](https://stacks.math.columbia.edu/tag/083K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The map on sections of the restriction of a map of modules to an étale scheme chart `V`,
over the identity chart of the algebraic space represented by `V`, is its map on sections over
`V`.

This is the map counterpart of
`AlgebraicGeometry.Space.etaleModulePullback_chartToSpace_obj_val_obj_idEtaleChart`:
restriction along an étale morphism is restriction of sections
(`AlgebraicGeometry.Space.QuasiCoherentDescent.etaleModulePullback_map_val_app`), and
postcomposing the identity chart with the structure morphism of `V` gives `V` back. -/
theorem etaleModulePullback_chartToSpace_map_val_app_idEtaleChart
    {F G : Modules.{u, u} B S hS Y.1 Y.2} (u : F ⟶ G) (V : SmallEtale B S hS Y.1) :
    ((etaleModulePullback B S hS (chartToSpace B S hS Y V)
          (isEtale_chartToSpace B S hS Y V)).map u).val.app
        (op (idEtaleChart B S hS ((SmallEtale.toOver B S hS Y.1).obj V))) =
      u.val.app (op V) :=
  QuasiCoherentDescent.etaleModulePullback_map_val_app B S hS
    (chartToSpace B S hS Y V) (isEtale_chartToSpace B S hS Y V) u _

end AlgebraicGeometry.Space

end
