/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/Vocabulary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary
public import SchemeTheory.MorphismsOfSchemes.FiniteType.UniversallyCatenary

/-!
# Base situations for Chow homology

A base situation is a locally Noetherian, universally catenary scheme `S` with a dimension function
`δ`. For a scheme `X` over `S` the relative dimension at a point `x` over `s` is
`δ(s) + trdeg κ(x)/κ(s)`.

## Main definitions

* `DCAG.Chow.relativeDimension`: the relative dimension attached to a dimension function `δ` on the
  base: at `x` it is the base value at `f x` plus the transcendence degree of `κ(x)` over `κ(f x)`.
* `DCAG.Chow.ChowSituation`: the base situation of chapter 42: a locally Noetherian, universally
  catenary scheme equipped with a dimension function on its underlying topological space.

## References

* [Stacks Project, Tag 02QL](https://stacks.math.columbia.edu/tag/02QL)
* [Stacks Project, Tag 02QP](https://stacks.math.columbia.edu/tag/02QP)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.Chow

/-- The relative dimension attached to a dimension function `δ` on the base: at `x` it is the base
value at `f x` plus the transcendence degree of `κ(x)` over `κ(f x)`. -/
def relativeDimension {X S : Scheme.{u}} (δ : DimensionFunction S) (f : X ⟶ S) (x : X) : ℤ :=
  letI := (f.residueFieldMap x).hom.toAlgebra
  δ (f x) + (Cardinal.toNat (Algebra.trdeg (S.residueField (f x)) (X.residueField x)) : ℤ)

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
