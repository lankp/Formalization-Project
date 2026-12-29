/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/Vocabulary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.WithBotTop
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import SchemeTheory.MorphismsOfSchemes.FiniteType.UniversallyCatenary
public import Preliminaries.Topology.Dimension.DimensionFunction
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The vocabulary of Chow homology

Chapter 42 of the Stacks Project builds Chow homology over a base scheme `S` which is locally
Noetherian, universally catenary, and equipped with a dimension function `δ : S → ℤ`. This
file collects the basic objects of that setting: the base situation itself, the dimension
function it induces on any scheme locally of finite type over `S`, the graded pieces of the
group of cycles cut out by that dimension function, and proper pushforward of cycles.

A cycle on a scheme `X` is a locally finite formal sum `∑ n_Z [Z]` of integral closed
subschemes of `X`; Mathlib's `AlgebraicGeometry.AlgebraicCycle` is exactly this, indexing the
integral closed subscheme `closure {x}` by its generic point `x`. The delta-dimension of
`closure {x}` is `δ (f x) + trdeg_{κ(f x)} κ(x)` where `f : X ⟶ S` is the structure morphism,
and `Z_k(X)` is the subgroup of cycles whose coefficients are supported on points of
delta-dimension `k`. A proper morphism `f : X ⟶ Y` over `S` pushes `Z_k(X)` into `Z_k(Y)` by
weighting each component by the degree of its function-field extension when the
delta-dimension is preserved, and by zero otherwise; this is `AlgebraicCycle.map` for the pair
of relative dimension functions, and the content here is that it respects the grading.

## Main definitions

* `DCAG.Chow.relativeDimension` — the relative dimension function
  `x ↦ δ (f x) + trdeg_{κ(f x)} κ(x)` attached to a dimension function on the base (Stacks 02JW).
* `DCAG.Chow.ChowSituation` — the base scheme of chapter 42, bundled with its local
  Noetherianity, universal catenarity, and dimension function (Stacks 02QL).

## Implementation notes

The transcendence degree of a residue-field extension is cardinal-valued in Mathlib; under the
locally-finite-type hypothesis it is finite, and `Cardinal.toNat` is used to land in `ℤ`. The
algebra structure on the residue field of the source point is the one induced by
`AlgebraicGeometry.Scheme.Hom.residueFieldMap`. Mathlib's `AlgebraicCycle` is Stacks' group of
cycles (tag 02QR): it is carried by `Function.locallyFinsupp`, and the equivalence between its
local finiteness of the *support* and Stacks' local finiteness of the *family of closed
subschemes* is `DCAG.Chow.locallyFinite_closure_singleton_iff`. `cyclesOfDimension` is an
`AddSubgroup` so that cycles of a fixed dimension inherit the group operations. The
delta-dimension of a whole scheme is valued in `EInt`, so that the empty supremum and an
unbounded family of component dimensions are both representable.

## References

* [Stacks Project, Tag 02JW](https://stacks.math.columbia.edu/tag/02JW)
* [Stacks Project, Tag 02QL](https://stacks.math.columbia.edu/tag/02QL)
* [Stacks Project, Tag 02QP](https://stacks.math.columbia.edu/tag/02QP)
* [Stacks Project, Tag 02QR](https://stacks.math.columbia.edu/tag/02QR)
* [Stacks Project, Tag 02R4](https://stacks.math.columbia.edu/tag/02R4)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### The relative dimension function -/

/-- The relative dimension attached to a dimension function `δ` on the base: at `x` it is the
base value at `f x` plus the transcendence degree of `κ(x)` over `κ(f x)`. -/
def relativeDimension {X S : Scheme.{u}} (δ : DimensionFunction S) (f : X ⟶ S) (x : X) : ℤ :=
  letI := (f.residueFieldMap x).hom.toAlgebra
  δ (f x) + (Cardinal.toNat (Algebra.trdeg (S.residueField (f x)) (X.residueField x)) : ℤ)

/-! ### The base situation -/

/-- The base situation of chapter 42: a locally Noetherian, universally catenary scheme equipped
with a dimension function on its underlying topological space. -/
@[stacks 02QL]
structure ChowSituation where
  /-- The base scheme. -/
  S : Scheme.{u}
  /-- The base scheme is locally Noetherian. -/
  [isLocallyNoetherian : IsLocallyNoetherian S]
  /-- The base scheme is universally catenary. -/
  isUniversallyCatenary : Scheme.IsUniversallyCatenary S
  /-- The chosen dimension function on the underlying topological space of the base scheme. -/
  dimensionFunction : DimensionFunction S

attribute [instance] ChowSituation.isLocallyNoetherian

end DCAG.Chow
