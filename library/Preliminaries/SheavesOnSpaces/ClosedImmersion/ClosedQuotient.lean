/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersion/ClosedQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import Preliminaries.SheavesOnSpaces.Functors.Module.ExactSupportSections

/-!
# A closed immersion of schemes, bundled as a closed quotient morphism of ringed spaces

The two conditions defining a closed quotient morphism of ringed spaces — a closed embedding of
underlying spaces and a surjective comorphism of structure sheaves — are proved for a closed
immersion of schemes in
`Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism`. This file does nothing
but package them into the structure that the adjunction between pushforward of sheaves of
modules and descent consumes.

## Main definitions

* `DCAG.ClosedImmersion.closedQuotientOfClosedImmersion`: the underlying morphism of ringed
  spaces of a closed immersion of schemes, as a
  `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces`.

## References

* [Stacks Project, Tag 0E2K](https://stacks.math.columbia.edu/tag/0E2K)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.ClosedImmersion

/-- The underlying morphism of ringed spaces of a closed immersion of schemes, bundled as a
closed quotient morphism of ringed spaces. This is the input of the adjunction between
pushforward of sheaves of modules and descent, and it is the
`closedQuotientOfClosedImmersion` of the tagged statement. -/
def closedQuotientOfClosedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] :
    RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.{u} where
  X := X.toRingedSpace
  Z := Z.toRingedSpace
  i := i.toLRSHom.toShHom
  isClosedEmbedding := isClosedEmbedding_base_toShHom i
  isLocallySurjective := isLocallySurjective_c_toShHom i

end DCAG.ClosedImmersion

end
