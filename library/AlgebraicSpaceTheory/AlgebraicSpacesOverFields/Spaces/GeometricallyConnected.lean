/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricallyConnected.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.PointsRelocalized
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.GeometricallyConnected
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.Varieties.Geometrically.ConnectedAffine
public import SchemeTheory.Varieties.Geometrically.IrreducibleGaloisAction

/-!
# The terminal object of a slice

## Main definitions

* `CategoryTheory.OverShriek.toYonedaMkId`: the morphism from a presheaf on `C / U` to the presheaf
  that `𝟙 U` represents

## Main results

* `CategoryTheory.OverShriek.subsingleton_yoneda_obj_mkId`: the values of that presheaf have at most
  one element
-/

@[expose] public section

open CategoryTheory Opposite
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

universe w v u

namespace CategoryTheory.OverShriek

variable {C : Type u} [Category.{v} C] {U V : C} (f : V ⟶ U) (X : (Over U)ᵒᵖ ⥤ Type v)

/-! ### The lower-shriek extension of a restriction as a product -/

/-- A set of morphisms to `𝟙 U` in `C / U` has at most one element. -/
theorem subsingleton_yoneda_obj_mkId {U : C} (W : (Over U)ᵒᵖ) :
    Subsingleton ((yoneda.obj (Over.mk (𝟙 U))).obj W) :=
  ⟨fun a b ↦ Over.OverMorphism.ext (by
    have ha : a.left = (Opposite.unop W).hom := by simpa using Over.w a
    have hb : b.left = (Opposite.unop W).hom := by simpa using Over.w b
    rw [ha, hb])⟩

/-- The morphism from a presheaf on `C / U` to the presheaf that the final object `𝟙 U` represents.
-/
def toYonedaMkId {U : C} (Y : (Over U)ᵒᵖ ⥤ Type v) : Y ⟶ yoneda.obj (Over.mk (𝟙 U)) where
  app W := ↾fun _ ↦ Over.homMk (Opposite.unop W).hom (by simp)
  naturality _ W' _ := by
    ext x
    exact (subsingleton_yoneda_obj_mkId W').elim _ _

end CategoryTheory.OverShriek
