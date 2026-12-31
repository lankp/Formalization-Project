/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Syntomic/Coverings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Basic

/-!
# Syntomic coverings

## Main definitions

* `AlgebraicGeometry.IsSyntomicCovering`: a family of syntomic morphisms whose images cover the
  target.

## References

* [Stacks Project, Tag 0225](https://stacks.math.columbia.edu/tag/0225)
-/

@[expose] public section

universe u v

namespace AlgebraicGeometry

/-- A family `fᵢ : Tᵢ ⟶ T` is a **syntomic covering** if every `fᵢ` is syntomic and their images
cover `T`.  An abbreviation, because it is a conjunction that is used as such. -/
@[stacks 0225] abbrev IsSyntomicCovering {T : AlgebraicGeometry.Scheme.{u}}
    {I : Type v} (X : I → AlgebraicGeometry.Scheme.{u}) (f : ∀ i, X i ⟶ T) : Prop :=
  (∀ i, Syntomic (f i)) ∧ (⋃ i, Set.range (f i)) = Set.univ

end AlgebraicGeometry
