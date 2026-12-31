/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/SmallEtaleQuasicoherentClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite direct sums of quasi-coherent modules on a site

## Main results

* `SheafOfModules.isQuasicoherentOnSite_isClosedUnderFiniteCoproducts`: quasi-coherent modules on a
  site are closed under finite direct sums.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u v r m

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{r})

/-- Quasi-coherent modules on a site are closed under finite direct sums. -/
@[ega "0 5.1.3" "special case", ega "I 4.1.1" "Direct sums: finite case"]
instance isQuasicoherentOnSite_isClosedUnderFiniteCoproducts
    [HasZeroObject (SheafOfModules.{m} R)] [HasFiniteCoproducts (SheafOfModules.{m} R)] :
    (isQuasicoherentOnSite.{u, v, r, m} R).IsClosedUnderFiniteCoproducts :=
  ObjectProperty.IsClosedUnderFiniteCoproducts.mk'

end SheafOfModules

end
