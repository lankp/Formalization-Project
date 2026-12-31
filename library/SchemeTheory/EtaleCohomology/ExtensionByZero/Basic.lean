/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/ExtensionByZero/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Compositions of étale morphisms

## References

* [Stacks Project, Tag 02GN](https://stacks.math.columbia.edu/tag/02GN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.Etale

/-- A composition of étale morphisms is étale. -/
@[sga "1 I 4.6"]
theorem isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
  Etale.instIsMultiplicativeScheme.toIsStableUnderComposition

end AlgebraicGeometry.Etale

attribute [local instance] AlgebraicGeometry.Etale.isStableUnderComposition
attribute [local instance] AlgebraicGeometry.Etale.instIsMultiplicativeScheme
