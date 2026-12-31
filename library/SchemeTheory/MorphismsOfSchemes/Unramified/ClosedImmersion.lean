/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Unramified/ClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.ClosedImmersion
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Closed immersions are unramified

* `AlgebraicGeometry.unramified_of_isClosedImmersion`: a closed immersion is unramified.

## References

* [Stacks Project, Tag 02GC](https://stacks.math.columbia.edu/tag/02GC)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Stacks 02GC, unramified morphisms.** A closed immersion is unramified. -/
@[stacks 02GC "unramified", ega "IV 17.3.3" "(i), special case"]
instance unramified_of_isClosedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] : Unramified i :=
  (unramified_iff_locallyOfFiniteType_and_formallyUnramified i).2 ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry
