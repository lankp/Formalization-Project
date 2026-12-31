/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/FaithfullyFlatStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.InvertiblePullbackFlat.Stalks

/-!
# Local rings after a field extension

The local rings of the base change of a scheme along a field extension are faithfully flat over the
local rings of the scheme.

## Main results

* `AlgebraicGeometry.faithfullyFlat_stalkMap_fieldExtension`: the homomorphism of local rings at a
  point of the base change is faithfully flat.

## References

* [Stacks Project, Tag 0C4Y](https://stacks.math.columbia.edu/tag/0C4Y)
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- Let `K / k` be a field extension, `x` a point of a `k`-scheme `X` and `y` a point of
`X ×ₖ Spec K` above `x`. The homomorphism `𝒪_{X, x} → 𝒪_{X ×ₖ Spec K, y}` is faithfully flat. -/
@[stacks 0C4Y "faithfully_flat_local"]
theorem faithfullyFlat_stalkMap_fieldExtension
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (x : X)
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}))
    (hy : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base y = x) :
    ((eqToHom (congrArg X.presheaf.stalk hy.symm)) ≫
      (pullback.fst f
        (Spec.map (CommRingCat.ofHom (algebraMap k K)))).stalkMap y).hom.FaithfullyFlat := by
  subst hy
  simpa using Flat.faithfullyFlat_stalkMap
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) y

end AlgebraicGeometry
