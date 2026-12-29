/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/RelativelyPure/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.MoreOnFlatness.PureModules.Purity

/-!
# Universal purity and base change

Universal purity along a fibre is equivalent to purity along the corresponding fibre after
every pointed base change. Consequently, universal purity relative to a base is equivalent to
purity relative to every base change.

## Main results

* `AlgebraicGeometry.relativeAssassin_eq_of_moduleIso`: the relative assassin is invariant
  under an isomorphism of modules.

## Implementation notes

A base change is expressed by an arbitrary cartesian square. Its module is specified up to
isomorphism with the canonical pullback rather than by equality; this includes the identity base
change and is invariant under choices of pullback objects. The pre-pure situations carry the
finite type and quasi-coherence hypotheses inherited by base change.

Invariance of the relative assassin under an isomorphism of modules is obtained from
`AlgebraicGeometry.associatedPoints_subset_of_mono` applied to the two halves of the
isomorphism on each fibre.

## References

* [Stacks Project, Tag 05J6](https://stacks.math.columbia.edu/tag/05J6)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The associated points of a module are invariant under an isomorphism: both halves of the
isomorphism are monomorphisms. -/
public theorem associatedPoints_eq_of_moduleIso {X : Scheme.{u}} {F G : X.Modules} (e : F ≅ G) :
    DCAG.Divisors.associatedPoints F = DCAG.Divisors.associatedPoints G :=
  Set.Subset.antisymm (associatedPoints_subset_of_mono e.hom)
    (associatedPoints_subset_of_mono e.inv)

/-- The relative assassin of a module along a morphism is invariant under an isomorphism of
modules. -/
public theorem relativeAssassin_eq_of_moduleIso {X S : Scheme.{u}} (f : X ⟶ S)
    {F G : X.Modules} (e : F ≅ G) :
    DCAG.Divisors.relativeAssassin f F = DCAG.Divisors.relativeAssassin f G := by
  ext x
  simp only [DCAG.Divisors.mem_relativeAssassin]
  refine exists_congr fun s => exists_congr fun xs => and_congr_left fun _ => ?_
  rw [associatedPoints_eq_of_moduleIso ((Scheme.Modules.pullback (f.fiberι s)).mapIso e)]

end AlgebraicGeometry
