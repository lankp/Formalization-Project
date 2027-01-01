/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/IntegralPushforwardExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
import SchemeTheory.EtaleCohomology.Descent.IntegralCase
import SchemeTheory.EtaleCohomology.Descent.PropertyB

/-!
# Direct images along integral morphisms

## Main results

* `DCAG.EtaleCohomology.smallEtalePushforward_preservesEpimorphisms_of_isIntegralHom`: the direct
  image of étale sheaves of sets along an integral morphism preserves epimorphisms.

## References

* [Stacks Project, Tag 04C2](https://stacks.math.columbia.edu/tag/04C2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u v

namespace DCAG.EtaleCohomology

/-- The direct image of étale sheaves of sets along an integral morphism preserves epimorphisms. -/
@[stacks 04C2 "(1), for sheaves of sets"]
theorem smallEtalePushforward_preservesEpimorphisms_of_isIntegralHom
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f] :
    ((smallEtaleBaseChange f).sheafPushforwardContinuous (Type v) (smallEtaleTopology Y)
      (smallEtaleTopology X)).PreservesEpimorphisms :=
  smallEtalePushforward_preservesEpimorphisms_of_hasPropertyB f (hasPropertyB_of_isIntegralHom f)

end DCAG.EtaleCohomology
