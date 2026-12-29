/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleClopenPart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPointSetDecomposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleOpenOnPoints
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The open-and-closed part cut out by an étale morphism which is closed over the base

Stacks 082H constructs its two pieces `W ⨿ V` of a base change `U ×_Y X` in two steps. First,
`V` is produced as the *image* of a scheme `Z₁` which is étale onto it and finite over `U`;
separatedness of `X ⟶ Y` makes that image both open and closed, and `W` is then defined as the
set-theoretic complement. This file carries out those two steps.

The openness is Tag 03IR, that an étale morphism of algebraic spaces is open on points, and the
closedness is part (1) of Tag 04NX, that a morphism whose composite to a further target is
universally closed has closed image as soon as the second morphism is separated. Both are
already available, so the content here is the combination and its consequence through
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ClopenPointSetDecomposition.lean`:
the image is a clopen
set of points, hence cuts out complementary open-and-closed subspaces.

## Main definitions

No new definitions are introduced.

## Main results

* `AlgebraicGeometry.Space.isClopen_range_pointsMap_of_isEtale_of_universallyClosed`: the image
  on points of an étale morphism whose composite to a separated target is universally closed is
  open and closed. These are steps 6 and 7 of the proof of Stacks 082H.
* `AlgebraicGeometry.Space.isClopen_range_pointsMap_of_isEtale_of_isFinite` and
  `AlgebraicGeometry.Space.exists_clopen_subspace_decomposition_of_isEtale_of_isFinite`: the
  same two statements with the universal closedness of the composite replaced by its
  *finiteness*, which is the form in which Stacks 082H has it.

## Implementation notes

In the application to Stacks 082H the morphism `k` is the projection `U ×_Y X ⟶ U`, which is
separated because `X ⟶ Y` is and separatedness is stable under base change
(`AlgebraicGeometry.Space.isSeparated_pullbackSnd`), and `z ≫ k` is the morphism `Z₁ ⟶ U`,
which Stacks 082H has as *finite*. Both forms of the hypothesis are stated: universal
closedness is what part (1) of Tag 04NX consumes, and finiteness is what the source supplies;
they are related by `AlgebraicGeometry.Space.universallyClosed_of_isFinite` of
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Spaces/IntegralUniversallyClosed.lean`,
which carries out the
affine-local-to-global passage from the affine test objects of Stacks 03ZP to the arbitrary
base changes of Stacks 03HI.

The finiteness hypothesis of
`AlgebraicGeometry.Space.isClopen_range_pointsMap_of_isEtale_of_isFinite` is **not** the
finiteness clause of the conclusion of Stacks 082H. It is finiteness of `z ≫ k`, which in the
application is `Z₁ ⟶ U`, the morphism produced by Tag 02LN in step 5; the clause of the
conclusion is finiteness of `V ⟶ U`, where `V` is the open-and-closed piece this file produces
as the image of `Z₁`. They are conditions on different morphisms, out of different objects, and
nothing here assumes any part of its own conclusion.

What is *not* here is the finiteness clause of Stacks 082H, that `V ⟶ U` is finite. The source
proves it by presenting `V` as the quotient of `Z₁` by the étale equivalence relation
`R = Z₁ ×_V Z₁` (Tag 0262, available as
`AlgebraicGeometry.Space.isCoequalizer_of_surjectiveEtale`), observing that `R` is closed in
`Z₁ ×_U Z₁` with finite projections, and then invoking Tag 03BM to see that `V` is an affine
*scheme*, Tag 03GN to see that `V ⟶ U` is proper and Tag 01WN to conclude that it is finite.
Tags 03BM, 03GN and 01WN are not in this development, which is why
`AlgebraicGeometry.Space.exists_clopen_part_of_isClopen_pointSet` stops short of that clause.

## References

* [Stacks Project, Tag 03IR](https://stacks.math.columbia.edu/tag/03IR)
* [Stacks Project, Tag 04NX](https://stacks.math.columbia.edu/tag/04NX)
* [Stacks Project, Tag 082H](https://stacks.math.columbia.edu/tag/082H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The clopen image -/

/-- **The image of an étale morphism which is universally closed over a separated base is open
and closed.** Let `z : Z ⟶ P` be an étale morphism of algebraic spaces over `S` and let
`k : P ⟶ W` be separated with `z ≫ k` universally closed. Then the image of `|Z|` in `|P|` is
both open and closed.

Openness is Tag 03IR and closedness is part (1) of Tag 04NX. This is the pair of steps by which
Stacks 082H produces its open-and-closed piece `V` as the image of a scheme étale onto it and
finite over the base. -/
@[sga "3 X 9.7.3" "more general"]
theorem isClopen_range_pointsMap_of_isEtale_of_universallyClosed
    {Z P W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hZ : IsAlgebraicSpace B S hS Z) (hP : IsAlgebraicSpace B S hS P)
    (hW : IsAlgebraicSpace B S hS W) (z : Z ⟶ P) (k : P ⟶ W)
    (hze : IsEtale B S hS z) (hzc : UniversallyClosed B S hS (z ≫ k))
    (hk : IsSeparated B S hS k) :
    _root_.IsClopen (Set.range (pointsMap B S hS Z z)) :=
  ⟨isClosed_range_of_comp_of_isSeparated B S hS hZ hP hW z k hzc hk,
    isOpen_range_pointsMap_of_isEtale B S hS z hZ hP hze⟩

/-! ### The clopen image from finiteness over the base -/

/-- **The image of an étale morphism which is finite over a separated base is open and
closed.** This is
`AlgebraicGeometry.Space.isClopen_range_pointsMap_of_isEtale_of_universallyClosed` with the
hypothesis in the form Stacks 082H supplies it: there `z ≫ k` is the morphism `Z₁ ⟶ U` of
step 5, which Tag 02LN produces as a finite morphism.

The finiteness hypothesis is on `z ≫ k`, not on the open-and-closed piece cut out by the
conclusion; see the implementation notes of this file. -/
@[sga "3 X 9.7.3" "more general"]
theorem isClopen_range_pointsMap_of_isEtale_of_isFinite
    {Z P W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hZ : IsAlgebraicSpace B S hS Z) (hP : IsAlgebraicSpace B S hS P)
    (hW : IsAlgebraicSpace B S hS W) (z : Z ⟶ P) (k : P ⟶ W)
    (hze : IsEtale B S hS z) (hzf : IsFinite B S hS (z ≫ k))
    (hk : IsSeparated B S hS k) :
    _root_.IsClopen (Set.range (pointsMap B S hS Z z)) :=
  isClopen_range_pointsMap_of_isEtale_of_universallyClosed B S hS hZ hP hW z k hze
    (universallyClosed_of_isFinite B S hS hZ hW hzf) hk

end AlgebraicGeometry.Space

end
