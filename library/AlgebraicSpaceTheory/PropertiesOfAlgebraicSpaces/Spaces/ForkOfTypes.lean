/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtaleGlobalSectionsFork.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The vertex of a limiting fork of types

## Main definitions

* `CategoryTheory.Limits.Fork.IsLimit.ptEquivSubtype`: the vertex of a limiting fork of types is the
  subtype on which the two maps agree.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v v' w w' t u

namespace CategoryTheory.Limits

/-- The vertex of a limiting fork of `f, g : X ⟶ Y` in the category of types is the subtype of the
elements `x` of `X` with `f x = g x`. -/
def Fork.IsLimit.ptEquivSubtype {X Y : Type v} {f g : X ⟶ Y} {c : Fork f g}
    (hc : IsLimit c) : c.pt ≃ {x : X // f x = g x} where
  toFun p := ⟨c.ι p, ConcreteCategory.congr_hom c.condition p⟩
  invFun y := (Fork.IsLimit.lift' hc (↾(fun _ : PUnit.{v + 1} ↦ y.1)) (by ext _; exact y.2)).1
    PUnit.unit
  left_inv p := by
    dsimp only
    refine ConcreteCategory.congr_hom (Fork.IsLimit.hom_ext hc
      (l := ↾(fun _ : PUnit.{v + 1} ↦ p)) ?_) PUnit.unit
    exact (Fork.IsLimit.lift' hc (↾(fun _ : PUnit.{v + 1} ↦ c.ι p))
      (by ext _; exact ConcreteCategory.congr_hom c.condition p)).2
  right_inv y := Subtype.ext (by
    dsimp only
    exact ConcreteCategory.congr_hom (Fork.IsLimit.lift' hc
      (↾(fun _ : PUnit.{v + 1} ↦ y.1)) (by ext _; exact y.2)).2 PUnit.unit)

end CategoryTheory.Limits
