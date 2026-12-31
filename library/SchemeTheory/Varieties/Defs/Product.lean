/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Product.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Composite
public import SchemeTheory.MoreOnGroupoidSchemes.Groupoids.OverField.Morphisms.Dimension
public import SchemeTheory.Varieties.FibreDimension
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.Varieties.Defs.Basic
public import SchemeTheory.Varieties.Geometrically.IrreducibleSeparablyClosed
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Products of varieties

Over an algebraically closed field the fibre product of two varieties is again a variety, and its
dimension is the sum of the dimensions of the two factors. Over a field that is not algebraically
closed the first assertion fails: the spectrum of the Gaussian rational field is a variety over
`ℚ`, but its self-product over `Spec ℚ` is reducible, hence not a variety; in fact it is the
disjoint union of two copies of the original spectrum.

## Main definitions

* `AlgebraicGeometry.GaussianRationals`: the field `ℚ(i)` inside `ℂ`.
* `AlgebraicGeometry.gaussianRationalsToRat`: its structure morphism over `ℚ`.

## Main results

* `AlgebraicGeometry.isVariety_pullback`: over an algebraically closed field, a product of
  varieties is a variety.
* `AlgebraicGeometry.isVariety_and_topologicalKrullDim_pullback`: over an algebraically closed
  field, both assertions at once.
* `AlgebraicGeometry.gaussianRationals_isVariety`: each factor is a variety.
* `AlgebraicGeometry.gaussianRationals_product_reducible`: their product is reducible.
* `AlgebraicGeometry.gaussianRationals_product_not_isVariety`: their product is not a variety.

## Implementation notes

A variety over `k` carries its structure morphism to `Spec k`, and its product is the categorical
pullback of the two structure morphisms, with structure morphism the first projection followed by
the structure morphism of the first factor.

The dimension is the topological Krull dimension of the underlying space, valued in `WithBot ℕ∞`.
The dimension formula is read off from the general product formula for schemes locally of finite
type over a field, which a variety is; so, unlike the assertion that the product is a variety, it
is stated over an arbitrary field, algebraic closedness of the ground field playing no part in it.
The source fixes an algebraically closed ground field and asserts both at once, which is what
`isVariety_and_topologicalKrullDim_pullback` states; its first conjunct is the product-variety
result it cites.

In the counterexample the two factors are the same spectrum. Reducibility there is witnessed by
the idempotent decomposition of `ℚ(i) ⊗_ℚ ℚ(i)`, whose two factors are cut out by the evaluation
map and its conjugate. Reducibility, failure to be a variety, and the disjoint-union isomorphism
are stated separately.

## References

* [Stacks Project, Tag 020G](https://stacks.math.columbia.edu/tag/020G)
* [Stacks Project, Tag 05P3](https://stacks.math.columbia.edu/tag/05P3)
* [Stacks Project, Tag 0AZM](https://stacks.math.columbia.edu/tag/0AZM)
* [Stacks Project, Tag 0B2M](https://stacks.math.columbia.edu/tag/0B2M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 05P3.** The fibre product of two varieties over an
algebraically closed field is a variety. -/
@[stacks 05P3]
public instance isVariety_pullback (k : Type u) [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [IsVariety k f] [IsVariety k g] :
    IsVariety k (pullback.fst f g ≫ f) := by
  have : GeometricallyIrreducible f :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k X f
  have : GeometricallyReduced f := geometricallyReduced_of_isReduced f
  have : GeometricallyIntegral f :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  constructor

end AlgebraicGeometry

end
