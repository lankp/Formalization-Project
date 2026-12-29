/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/StalkCokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.StalkAcyclic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The stalk of a cokernel, and an elementwise criterion for a map out of a cokernel

Let `𝒪` be a sheaf of rings on a topological space `X`. Taking stalks at a point `x` is a
functor from sheaves of `𝒪`-modules to modules over the stalk ring `𝒪_x` which preserves all
colimits (`AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits`, Stacks 01AH), so
in particular it carries a cokernel to a cokernel: the stalk of `coker f` *is* the cokernel of
the stalk map of `f`.

Combining that identification with the fact that isomorphy of sheaves of modules is detected
on stalks (`AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap`, Stacks 01AG) gives
the criterion this file is for: a map `coker f ⟶ N` obtained by descending a morphism
`φ : B ⟶ N` which kills `f` is an isomorphism exactly when, at every point of `X`, the map
`coker (f_x) ⟶ N_x` obtained by descending `φ_x` is bijective. The right-hand side is an
elementwise statement about modules over one ring, so a surjectivity and an injectivity proof
carried out at the ring level can be fed into it directly.

## Implementation notes

`stalkFunctor_preservesColimits` is stated at the unindexed `PreservesColimits`, whose shape
universe is that of the target category of modules; cokernels are colimits over
`CategoryTheory.Limits.WalkingParallelPair`, which lives in `Type 0`. The two are bridged by
`CategoryTheory.Limits.preservesSmallestColimits_of_preservesColimits`, recorded here as the
instance `AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesSmallestColimits` so that
`CategoryTheory.Limits.PreservesCokernel` is found by synthesis.

The criterion is stated about an arbitrary `CategoryTheory.Limits.cokernel.desc`, with the
morphism being descended and the proof that it kills `f` left free. That is the shape in which
`CochainComplex.mappingCone.isIso_homologyMap_zero_iff` presents the comparison map of
Stacks 0E1Y: there `f` is a differential, `φ` is a component of a null homotopy followed by a
cokernel projection, and nothing further is known about either.

## References

* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}}
  (𝒪 : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (x : X)

/-- The stalk functor preserves colimits of diagrams indexed by a category in `Type 0`.

This is `AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits` with its shape
universe lowered. It is needed as a separate instance because the colimits defining kernels
and cokernels are indexed by `CategoryTheory.Limits.WalkingParallelPair`, a category in
`Type 0`, whereas the unindexed `CategoryTheory.Limits.PreservesColimits` refers to the
universe of the category of modules over the stalk ring. -/
@[ega "0 4.3.2" "special case"]
instance stalkFunctor_preservesSmallestColimits :
    PreservesColimitsOfSize.{0, 0} (stalkFunctor 𝒪 x) :=
  preservesSmallestColimits_of_preservesColimits _

end AlgebraicGeometry.SheafOfModules

end
