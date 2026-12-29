/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/Shift/ValueShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init
public import Preliminaries.DerivedCategories.Morphisms
public import Preliminaries.Categories.Localization.Saturated.Closure
public import Preliminaries.Categories.Localization.Saturated.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Derived functors and shifts: values

Values of the right and left derived functors in Situation 13.14.1 are compatible with shifts
and invariant under isomorphisms of objects ([Stacks, Tag 05SU]).

## References

* [Stacks, Tag 05SU](https://stacks.math.columbia.edu/tag/05SU)
-/

section

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-
# Problem Description

Stacks Project, Lemma 13.14.5 (Tag 05SU): "Derived functors are compatible with shifts."

We work in Situation 13.14.1 (Tag 05S7): `F : D ⥤ D'` is an exact functor of
triangulated categories, and `S` is a saturated multiplicative system in `D`
compatible with the triangulated structure on `D`.

For an object `X` of `D`:
* the right derived functor `RF` is *defined at* `X` if the ind-object
  `(X/S) ⥤ D'`, `(s : X ⟶ X') ↦ F(X')`, is essentially constant; the value is `RF(X)`;
* the left derived functor `LF` is *defined at* `X` if the pro-object
  `(S/X) ⥤ D'`, `(s : X' ⟶ X) ↦ F(X')`, is essentially constant; the value is `LF(X)`.

Here `X/S` is the (filtered) category of arrows `s : X ⟶ X'` in `S` with source `X`,
and `S/X` is the (cofiltered) category of arrows `s : X' ⟶ X` in `S` with target `X`.

Main statements (for `X` an object of `D` and `n : ℤ`):
1. `RF` is defined at `X` iff `RF` is defined at `X[n]`; and there is a canonical
   isomorphism `RF(X)[n] ≅ RF(X[n])` between the values.
2. `LF` is defined at `X` iff `LF` is defined at `X[n]`; and there is a canonical
   isomorphism `LF(X)[n] ≅ LF(X[n])` between the values.

## Remarks on the formalization

"Defined at" and "value" are those of Tag 05S9: a value of `RF` at `X` is a cocone `c` on the
ind-object over `S.Under ⊤ X` with `CategoryTheory.Functor.IsRightDerivedValueAt F S X c`, i.e.
carrying the essential-constancy data of Tag 05PU(1), and `c.pt` is `RF(X)`; dually for `LF`. A
value is a colimit (resp. limit) cocone (resp. cone), so it is unique up to unique isomorphism,
and the canonical isomorphism of the lemma is the comparison of colimits.

## Remarks on the "canonical isomorphism" of values

The mathematical heart of Lemma 13.14.5 is that the shift `[n]` carries the diagram
defining `RF` at `X` (up to the canonical natural isomorphism `F(X'[n]) ≅ F(X')[n]`
coming from `F.CommShift`) to the diagram defining `RF` at `X[n]`.  Consequently, if `c`
exhibits a value of `RF` at `X`, then `shiftCocone` exhibits `c.pt[n]` as a value of `RF` at
`X[n]` (`isRightDerivedValueAt_shiftCocone`).  Combined with the uniqueness of the value,
this produces the **canonical isomorphism** `RF(X)[n] ≅ RF(X[n])` of Lemma 13.14.5, here
returned as genuine `Iso` *data* by the `noncomputable def`s `rightDerived_value_shift_iso` /
`leftDerived_value_shift_iso`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe v v' u u'

namespace DCAG.DerivedShift

/-!
## The categories `X/S` and `S/X` and the defining diagrams (Stacks, Definition 13.14.2)

The shift and isomorphism invariance below are proved on the presentation of `X/S`, resp. `S/X`,
as the full subcategory of `Under X`, resp. `Over X`, cut out by `S`. The values of `RF` and `LF`
in the sense of Tag 05S9 (`CategoryTheory.Functor.IsRightDerivedValueAt`,
`CategoryTheory.Functor.IsLeftDerivedValueAt`) live on the canonical comma categories
`S.Under ⊤ X` and `S.Over ⊤ X`; the equivalences `rightFractionCatEquiv`, `leftFractionCatEquiv`
identify the two presentations, the diagrams agreeing on the nose.
-/

section Diagrams

variable {D : Type u} [Category.{v} D] {D' : Type u'} [Category.{v'} D']

/-- The category `X/S`: arrows `s : X ⟶ X'` in `S` with source `X`, realized as the
full subcategory of `Under X` of those objects `f` with `S f.hom`. -/
@[sga "4½ Etat_0 2.6.4"]
abbrev RightFractionCat (S : MorphismProperty D) (X : D) : Type _ :=
  ObjectProperty.FullSubcategory (fun f : Under X => S f.hom)

/-- The diagram `(X/S) ⥤ D'`, `(s : X ⟶ X') ↦ F(X')`, defining `RF` at `X`. -/
@[implicit_reducible]
noncomputable def rightDiagram (F : D ⥤ D') (S : MorphismProperty D) (X : D) :
    RightFractionCat S X ⥤ D' :=
  ObjectProperty.ι _ ⋙ Under.forget X ⋙ F

/-- `rightDiagram F S X` sends an object `s : X ⟶ X'` of `X/S` to `F(X')`. -/
@[simp] lemma rightDiagram_obj (F : D ⥤ D') (S : MorphismProperty D) (X : D)
    (a : RightFractionCat S X) : (rightDiagram F S X).obj a = F.obj a.1.right := rfl

end Diagrams

/-!
## Situation 13.14.1 (Tag 05S7) and the main lemma (Tag 05SU)

`D`, `D'` are triangulated categories, `F : D ⥤ D'` is an exact (triangulated) functor:
it is `Additive`, commutes with the shift (`F.CommShift ℤ`), and sends distinguished
triangles to distinguished triangles (`F.IsTriangulated`).  `S` is a saturated
multiplicative system in `D` compatible with the triangulated structure.
-/

end DCAG.DerivedShift

end

end
