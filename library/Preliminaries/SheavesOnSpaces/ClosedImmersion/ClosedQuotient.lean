/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersion/ClosedQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import Preliminaries.SheavesOnSpaces.Functors.Module.ExactSupportSections

/-!
# Closed immersions of schemes as closed quotient morphisms

## Main definitions

* `DCAG.ClosedImmersion.closedQuotientOfClosedImmersion`: the morphism of ringed spaces of a
  closed immersion of schemes is a closed embedding with a surjective morphism of structure
  sheaves.

## References

* [Stacks Project, Tag 0E2K](https://stacks.math.columbia.edu/tag/0E2K)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.ClosedImmersion

/-- The morphism of ringed spaces of a closed immersion of schemes, as a closed quotient morphism.
-/
def closedQuotientOfClosedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] :
    RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.{u} where
  X := X.toRingedSpace
  Z := Z.toRingedSpace
  i := i.toLRSHom.toShHom
  isClosedEmbedding := isClosedEmbedding_base_toShHom i
  isLocallySurjective := isLocallySurjective_c_toShHom i

end DCAG.ClosedImmersion
