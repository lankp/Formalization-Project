/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Intersection/Projections/MovingFamilyDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Composite
public import SchemeTheory.MoreOnGroupoidSchemes.Groupoids.OverField.Morphisms.Dimension
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Dimension.NowhereDense
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Two dimension bounds for a moving family

A dimension count for a family of projections needs two inequalities, both of which are
general and neither of which is about projections.

The first is that the dimension of a topological space does not grow along a continuous closed
surjection: the image of such a map has dimension at most that of the source.

The second bounds the dimension of a scheme `X` over a field by the dimension of an
intermediate scheme `Y` plus the dimensions of the fibres of `X ⟶ Y`:

```
dim X ≤ dim Y + sup_x dim_x X_{f(x)}.
```

For a family parametrised by `Y`, the second inequality turns a bound on each member of the
family into a bound on the total space, and the first then transports that bound to the image
of the total space under a proper map.

## Main results

* `Topology.topologicalKrullDim_add_one_le_of_ne_univ`: in an irreducible Noetherian space a
  proper closed subset has dimension at least one less.

## Implementation notes

The first statement is **Stacks Tag 02JF**, which is already available in the generality of a
surjection along which specializations or generalizations lift
(`Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap`); a
closed map is a specializing map, so only the hypotheses have to be rearranged. The Noetherian
hypothesis one would need for the component-counting proof is therefore not imposed; what is
needed instead is that the target be sober, which every scheme is. The source needs no
hypothesis at all.

The second statement is the global form of **Stacks Tag 02JS**,
`AlgebraicGeometry.topologicalKrullDimAt_fiber_comp_le_add`, which compares the three
successive fibres of a composition `X ⟶ Y ⟶ S` at a point. Over a one-point base the fibre of
a morphism is its own source
(`AlgebraicGeometry.topologicalKrullDimAt_eq_fiber_of_subsingleton`), so two of the three local
dimensions appearing there are the local dimensions of `X` and of `Y`, leaving the fibre of
`f : X ⟶ Y` as the only fibre in the statement. Passing from local to global dimensions is the
supremum formula of **Stacks Tag 0B7I**, used only in the direction `≤`, which is why no
finiteness or irreducibility hypothesis is needed and why the inequality cannot be upgraded to
an equality: the two suprema are over the same index set `X`, but a point realising the
dimension of `Y` need not be the image of a point realising the dimension of a fibre.

The empty case needs no separate treatment: both sides are then `⊥`, the supremum over an empty
index type, since `⊥` is absorbing for the addition of `WithBot ℕ∞`.

## References

* [Stacks Project, Tag 02JF](https://stacks.math.columbia.edu/tag/02JF)
* [Stacks Project, Tag 02JS](https://stacks.math.columbia.edu/tag/02JS)
* [Stacks Project, Tag 0B7I](https://stacks.math.columbia.edu/tag/0B7I)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Topology

/-- **In an irreducible Noetherian space a proper closed subset has dimension at least one
less.** A nonempty open subset of an irreducible space is dense, so a closed subset with
nonempty interior is everything; a proper closed subset is therefore nowhere dense, and
`IsNowhereDense.topologicalKrullDim_add_one_le` applies. -/
theorem topologicalKrullDim_add_one_le_of_ne_univ {X : Type*}
    [TopologicalSpace X] [NoetherianSpace X] [IrreducibleSpace X] {S : Set X}
    (hS : IsClosed S) (hne : S ≠ Set.univ) :
    topologicalKrullDim S + 1 ≤ topologicalKrullDim X := by
  refine IsNowhereDense.topologicalKrullDim_add_one_le ?_ hS
  rw [IsNowhereDense, hS.closure_eq]
  by_contra hint
  have hopen : (interior S).Nonempty := Set.nonempty_iff_ne_empty.mpr hint
  have hdense : Dense (interior S) := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    have h := (IrreducibleSpace.isIrreducible_univ X).2 U (interior S) hU isOpen_interior
      (by simpa using hUne) (by simpa using hopen)
    simpa using h
  refine hne (Set.eq_univ_of_univ_subset ?_)
  rw [← hS.closure_eq]
  exact hdense.closure_eq ▸ closure_mono interior_subset

end Topology

end
