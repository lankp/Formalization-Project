/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiProjective/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-projective morphisms

A morphism of finite type is quasi-projective if its source has an invertible module that is ample
relative to it.

## Main definitions

* `AlgebraicGeometry.IsQuasiProjective`: quasi-projective morphisms.

## References

* [EGA II, Definition 5.3.1]
* [Stacks Project, Tag 01VW](https://stacks.math.columbia.edu/tag/01VW)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes is quasi-projective if it is of finite type and its source has an
invertible module that is ample relative to it. -/
@[stacks 01VW "quasi-projective", ega "II 5.3.1"]
abbrev IsQuasiProjective {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  (LocallyOfFiniteType f ∧ QuasiCompact f) ∧
    ∃ L : X.Modules, ∃ hL : DCAG.SheafOfModules.IsInvertible X.presheaf
        X.ringCatSheaf.2 L,
      letI : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L := hL
      DCAG.RelativeAmple.IsRelativelyAmple f L

end AlgebraicGeometry
