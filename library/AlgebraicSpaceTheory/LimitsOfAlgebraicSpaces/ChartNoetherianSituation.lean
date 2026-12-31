/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ChartNoetherianSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.NoetherianSystem

/-!
# The objects after an index of a directed preorder

## Main definitions

* `CategoryTheory.iciOpEquivalenceOverOp`: the opposite of the elements `≥ i` is the category of
  objects of `Iᵒᵖ` over `op i`.

## References

* [Stacks Project, Tag 0CP6](https://stacks.math.columbia.edu/tag/0CP6)
-/

@[expose] public section

open CategoryTheory Opposite

universe v

/-- The elements `≥ i` of a directed preorder are directed. -/
instance Set.Ici.instIsDirectedOrder {I : Type v} [Preorder I] [IsDirectedOrder I] (i : I) :
    IsDirectedOrder (Set.Ici i) where
  directed a b := by
    obtain ⟨c, hac, hbc⟩ := exists_ge_ge a.1 b.1
    exact ⟨⟨c, a.2.trans hac⟩, hac, hbc⟩

namespace CategoryTheory

variable {I : Type v} [Preorder I]

/-- An element `j ≥ i` as an object over `op i`. -/
def iciOpToOverOp (i : I) : (Set.Ici i)ᵒᵖ ⥤ Over (op i) where
  obj j := Over.mk (homOfLE j.unop.property).op
  map f := Over.homMk (homOfLE (show _ ≤ _ from leOfHom f.unop)).op (Subsingleton.elim _ _)
  map_id _ := Over.OverMorphism.ext (Subsingleton.elim _ _)
  map_comp _ _ := Over.OverMorphism.ext (Subsingleton.elim _ _)

/-- An object over `op i` as an element `j ≥ i`. -/
def overOpToIciOp (i : I) : Over (op i) ⥤ (Set.Ici i)ᵒᵖ where
  obj j := op ⟨j.left.unop, leOfHom j.hom.unop⟩
  map f := (homOfLE (show (⟨_, _⟩ : Set.Ici i) ≤ ⟨_, _⟩ from leOfHom f.left.unop)).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The opposite of the elements `≥ i` is the category of objects over `op i`. -/
def iciOpEquivalenceOverOp (i : I) : (Set.Ici i)ᵒᵖ ≌ Over (op i) where
  functor := iciOpToOverOp i
  inverse := overOpToIciOp i
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ Subsingleton.elim _ _
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    Over.OverMorphism.ext (Subsingleton.elim _ _)

/-- The functor of the equivalence is `iciOpToOverOp`. -/
@[simp]
lemma iciOpEquivalenceOverOp_functor (i : I) :
    (iciOpEquivalenceOverOp i).functor = iciOpToOverOp i :=
  rfl

end CategoryTheory
