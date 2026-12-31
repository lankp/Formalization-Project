/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germs/FiberDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.Germs.EtaleLocalDimension
public import SchemeTheory.Descent.Germs.FiberLocalRingDimension

/-!
# The dimension of a fibre at a point is étale local

The fibre of a morphism of germs of schemes has the same dimension at the point after étale changes
of the source and the target.

## Main definitions

* `AlgebraicGeometry.HasFiberDimensionAt`: the fibre has dimension `d` at the point.

## Main results

* `AlgebraicGeometry.fiberDimensionAt_isEtaleLocalOnSourceAndTarget`: this property is étale local
  on the source and the target.
* `AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_etale_square`: the same for a commutative
  square of schemes.

## References

* [Stacks Project, Tag 04NL](https://stacks.math.columbia.edu/tag/04NL)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

open CategoryTheory
open MorphismOfGerms

/-- In a commutative square of schemes with étale vertical morphisms, the fibres of the horizontal
ones have the same local dimension at a point `x'` and at its image. -/
theorem topologicalKrullDimAt_fiber_eq_of_etale_square
    {U' U V' V : Scheme.{u}}
    (f' : U' ⟶ V') (g' : U' ⟶ U) (g : V' ⟶ V) (f : U ⟶ V)
    [Etale g'] [Etale g] (h : g' ≫ f = f' ≫ g) (x' : U') :
    topologicalKrullDimAt (f'.fiber (f' x')) (f'.asFiber x') =
      topologicalKrullDimAt (f.fiber (f (g' x'))) (f.asFiber (g' x')) :=
  have := etale_fiberMap f' g' g f h (f' x')
  (topologicalKrullDimAt_eq_of_etale (fiberMap f' g' g f h (f' x')) _).trans
    (apply_fiberMap_asFiber (fun Z z ↦ topologicalKrullDimAt Z z) f' g' g f h x')

/-- The fibre of a morphism of germs has dimension `d` at the point. -/
abbrev HasFiberDimensionAt (d : ℕ∞)
    {X S : GermOfScheme.{u}} (f : MorphismOfGerms X S) : Prop :=
  ∃ g : MorphismOfGerms.Representative X S,
    MorphismOfGerms.mk g = f ∧
      topologicalKrullDimAt (g.hom.fiber (g.hom ⟨X.point, g.mem_source⟩))
        (g.hom.asFiber ⟨X.point, g.mem_source⟩) = (d : WithBot ℕ∞)

/-- The dimension of the fibre of a morphism of germs at the point is étale local on the source and
the target. -/
@[stacks 04NL]
theorem fiberDimensionAt_isEtaleLocalOnSourceAndTarget (d : ℕ∞) :
    MorphismOfGerms.IsEtaleLocalOnSourceAndTarget (@HasFiberDimensionAt.{u} d) :=
  isEtaleLocalOnSourceAndTarget_of_pointInvariant
    (δ := fun f x ↦ topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x))
    topologicalKrullDimAt_fiber_eq_of_etale_square (d : WithBot ℕ∞)

end AlgebraicGeometry
