/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteType/DimensionFormulaGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic
public import SchemeTheory.Varieties.Defs.Dimension.ResidueField
public import Preliminaries.CommutativeAlgebra.DimensionFormula.OneGeneratorStep
public import Preliminaries.CommutativeAlgebra.DimensionFormula.GeneratorInduction
public import Preliminaries.Topology.Irreducible.GenericPoints
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The dimension formula without integrality assumptions

Let `f : X ⟶ S` be locally of finite type with `S` locally Noetherian and let `x` be a point of
`X`. The dimension formula for integral schemes (Stacks 02JU,
`AlgebraicGeometry.localDimension_add_trdeg_le`) compares `dim 𝒪_{X,x}` with `dim 𝒪_{S,f x}`,
correcting by the transcendence degree of the function field extension. Dropping integrality,
the function-field term is replaced by the largest transcendence degree
`trdeg_{κ(f η)} κ(η)` of a residue field extension at a generic point `η` of an irreducible
component of `X` through `x`:

`dim 𝒪_{X,x} + trdeg_{κ(f x)} κ(x) ≤ dim 𝒪_{S,f x} + E`.

The proof reads both sides on a pair of compatible affine charts `x ∈ V ≤ f ⁻¹ U`: the two local
dimensions become the heights of the primes of `Γ(X, V)` and `Γ(S, U)` cut out by `x` and `f x`,
the residue-field extension becomes the residue-field extension of those primes, and the generic
points of the irreducible components of `X` through `x` become the minimal primes of `Γ(X, V)`
contained in the prime of `x`. That turns the statement into
`height_add_trdeg_residue_le_of_forall_minimalPrimes`.

## Main definitions

No new definitions are introduced.

## Implementation notes

The bound `E` is a parameter rather than the supremum over the generic points through `x`; the
two formulations are equivalent, and the parametrised one is what the consumers of the formula
have at hand. The transcendence degrees are `Cardinal`-valued and are moved into `ℕ∞` by
`Cardinal.toENat`, matching Stacks 02FX
(`AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg`); the
`κ(f x)`-algebra structure on `κ(x)` is not an instance, so it is supplied inline.

## References

* [Stacks Project, Tag 02JU](https://stacks.math.columbia.edu/tag/02JU)
* [Stacks Project, Tag 01J7](https://stacks.math.columbia.edu/tag/01J7)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The point of an affine open cut out by a prime of its section ring lies in that open. -/
theorem mem_of_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (r : PrimeSpectrum Γ(X, U)) : hU.fromSpec r ∈ U := by
  have hmem : hU.fromSpec r ∈ Set.range hU.fromSpec.base := ⟨r, rfl⟩
  rwa [hU.range_fromSpec] at hmem

/-- The prime of the section ring cut out by the point of an affine open determined by a prime
is that prime again. -/
theorem primeIdealOf_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (r : PrimeSpectrum Γ(X, U)) :
    hU.primeIdealOf ⟨hU.fromSpec r, mem_of_fromSpec hU r⟩ = r :=
  hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)

end AlgebraicGeometry

end
