/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleBridge/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.Invertible
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic

/-!
# The two invertibility predicates of Tag 01CS agree

The invertibility predicate of [Stacks, Tag 01CS] is available as two constants,
`AlgebraicGeometry.SheafOfModules.IsInvertible` and `DCAG.SheafOfModules.IsInvertible`, each
asserting that tensoring on the left with `L` is an equivalence `F` satisfying its own copy of the
universal property `TensorLeftUniversal`. This file shows that the two predicates are equivalent.

## Main results

* `DCAG.InvertibleBridge.isInvertible_iff`: the two invertibility predicates are equivalent.
* `DCAG.InvertibleBridge.stacksIsInvertible_of_algebraicGeometryIsInvertible` and
  `DCAG.InvertibleBridge.algebraicGeometryIsInvertible_of_stacksIsInvertible`: the two
  implications, with the hypothesis taken as an instance argument.

## Implementation notes

The two copies of `TensorLeftUniversal` have the same fields `ι` and `bijective` at the same
types, so the passage between them is field-for-field.

No instance is declared in either direction, so that instance search for one predicate never
searches for the other.

The triviality predicates `AlgebraicGeometry.SheafOfModules.IsTrivial` and
`DCAG.SheafOfModules.IsTrivial` are both `abbrev`s for `Nonempty (L ≅ 𝒪)`, so they are already
interchangeable.

## References

* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open CategoryTheory

universe v u w

namespace DCAG.InvertibleBridge

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {hO : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O)}
  {L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)}
  {F : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⥤
    SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)}

/-- The invertibility predicates `AlgebraicGeometry.SheafOfModules.IsInvertible` and
`DCAG.SheafOfModules.IsInvertible` of a sheaf of modules `L` are equivalent. -/
theorem isInvertible_iff :
    AlgebraicGeometry.SheafOfModules.IsInvertible O hO L ↔
      DCAG.SheafOfModules.IsInvertible O hO L :=
  (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry O hO L).symm

/-- A sheaf of modules invertible in the sense of `AlgebraicGeometry.SheafOfModules.IsInvertible`
is invertible in the sense of `DCAG.SheafOfModules.IsInvertible`. -/
theorem stacksIsInvertible_of_algebraicGeometryIsInvertible
    [AlgebraicGeometry.SheafOfModules.IsInvertible O hO L] :
    DCAG.SheafOfModules.IsInvertible O hO L :=
  isInvertible_iff.mp ‹_›

/-- A sheaf of modules invertible in the sense of `DCAG.SheafOfModules.IsInvertible` is
invertible in the sense of `AlgebraicGeometry.SheafOfModules.IsInvertible`. -/
theorem algebraicGeometryIsInvertible_of_stacksIsInvertible
    [DCAG.SheafOfModules.IsInvertible O hO L] :
    AlgebraicGeometry.SheafOfModules.IsInvertible O hO L :=
  isInvertible_iff.mpr ‹_›

end DCAG.InvertibleBridge

end
