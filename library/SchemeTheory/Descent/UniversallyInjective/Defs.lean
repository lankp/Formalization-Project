/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/UniversallyInjective/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.Tags.StacksAttribute

/-!
# Universally injective ring maps

A ring map is universally injective when its underlying linear map over the source ring
remains injective after tensoring with every module. Split injections are universally
injective, and so are faithfully flat ring maps.

## Main definitions

* `Algebra.UniversallyInjective` is universal injectivity of a ring map viewed as a morphism
  of modules over its source.

## Implementation notes

A ring map is represented by an `Algebra` structure, whose underlying linear map is
`Algebra.linearMap`. Universal injectivity of that linear map is the canonical notion
`UniversallyInjective`, so the ring-map predicate is defined directly in its terms. For rings,
a left inverse of the algebra map is expressed as a ring homomorphism, and the module splitting
is a linear left inverse.

## References

* [Stacks Project, Tag 08WL](https://stacks.math.columbia.edu/tag/08WL)
* [Stacks Project, Tag 08WM](https://stacks.math.columbia.edu/tag/08WM)
* [Stacks Project, Tag 08WP](https://stacks.math.columbia.edu/tag/08WP)
-/

@[expose] public section

universe u v

/-- A ring map `R → S` is universally injective as a map of `R`-modules: for every `R`-module
`Q`, the map `(Algebra.linearMap R S) ⊗ id_Q` is injective. -/
@[stacks 08WL]
def Algebra.UniversallyInjective (R : Type u) [CommRing R] (S : Type u) [CommRing S]
    [Algebra R S] : Prop :=
  _root_.UniversallyInjective (Algebra.linearMap R S)
