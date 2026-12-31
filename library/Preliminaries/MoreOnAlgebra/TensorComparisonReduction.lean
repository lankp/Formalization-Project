/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorComparisonReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.MoreOnAlgebra.Adjunction.BaseChangeSquareAction

/-!
# Naturality of the tensor comparison

The comparison of tensor endofunctors across a square of adjunctions is natural.

## Main results

* `DCAG.CategoryTheory.BaseChange.tensorComparisonOfIso_naturality`: the comparison of the two
  endofunctors across a square of adjunctions is natural.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
* [Stacks Project, Tag 06Y4](https://stacks.math.columbia.edu/tag/06Y4)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace DCAG.CategoryTheory.BaseChange

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {A' : Type u₃} {B' : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} A'] [Category.{v₄} B']
  {Lf : A ⥤ B} {Rf : B ⥤ A} {Lf' : A' ⥤ B'} {Rf' : B' ⥤ A'}
  {Lg : A ⥤ A'} {Lg' : B ⥤ B'}

/-- The comparison of the two endofunctors across the square is natural. For any four
isomorphisms `pf`, `pf'`, `γ`, `Θ` (no mate condition is assumed),
`DCAG.CategoryTheory.BaseChange.tensorComparisonOfIso pf pf' γ Θ` is natural in the object it
is read at. -/
theorem tensorComparisonOfIso_naturality {Tens : A ⥤ A} {Tens' : A' ⥤ A'}
    (pf : Lf ⋙ Rf ≅ Tens) (pf' : Lf' ⋙ Rf' ≅ Tens')
    (γ : Lf ⋙ Lg' ≅ Lg ⋙ Lf') (Θ : Lg' ⋙ Rf' ≅ Rf ⋙ Lg) {X Y : A} (h : X ⟶ Y) :
    Lg.map (Tens.map h) ≫ tensorComparisonOfIso pf pf' γ Θ Y =
      tensorComparisonOfIso pf pf' γ Θ X ≫ Tens'.map (Lg.map h) := by
  have h1 := pf.inv.naturality h
  have h2 := Θ.inv.naturality (Lf.map h)
  have h3 := γ.hom.naturality h
  have h4 := pf'.hom.naturality (Lg.map h)
  dsimp only [Functor.comp_map, Functor.comp_obj] at h1 h2 h3 h4
  have h34 : Rf'.map (Lg'.map (Lf.map h)) ≫ Rf'.map (γ.hom.app Y) ≫ pf'.hom.app (Lg.obj Y) =
      Rf'.map (γ.hom.app X) ≫ pf'.hom.app (Lg.obj X) ≫ Tens'.map (Lg.map h) := by
    rw [← Category.assoc, ← Rf'.map_comp, h3, Rf'.map_comp, Category.assoc, h4]
  dsimp only [tensorComparisonOfIso]
  simp only [Category.assoc]
  rw [← Category.assoc (Lg.map (Tens.map h)), ← Lg.map_comp, h1, Lg.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h2, h34]

end DCAG.CategoryTheory.BaseChange
