/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ChartNoetherianSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.NoetherianSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent

/-!
# The limit-Noetherian situation carried by an affine chart of a stage

Let `B = lim_i B_i` be the limit of a directed inverse system of Noetherian algebraic spaces
over a scheme `S` with affine transition morphisms — an
`AlgebraicGeometry.Space.NoetherianLimitSystem`, Stacks 0CP6 — and let `U_i ⟶ B_i` be an affine
scheme-valued point of one of its stages. Base changing the later stages along it produces the
system of affine charts `U_{i'} = B_{i'} ×_{B_i} U_i` of
`AlgebraicGeometry.Space.AffineChartSystem`, whose limit is the chart `B ×_{B_i} U_i` of the
limit space. This file exhibits that system of charts as an
`AlgebraicGeometry.LimitNoetherianSituation` on the stages above `i`, which is the shape in
which the scheme-theoretic results about limits of Noetherian schemes are stated.

Two indexings have to be reconciled for this. A chart system is indexed by the slice
`Over (op i)` of `Iᵒᵖ`, because that is how a later stage together with its transition morphism
to the stage `i` is presented; a limit-Noetherian situation is indexed by the opposite of a
directed preorder. The stages above `i` form the directed preorder `Set.Ici i`, and
`CategoryTheory.iciOpEquivalenceOverOp` identifies `(Set.Ici i)ᵒᵖ` with `Over (op i)`: a
morphism `op i' ⟶ op i` of `Iᵒᵖ` is exactly an inequality `i ≤ i'`.

## Main definitions

* `CategoryTheory.iciOpToOverOp`, `CategoryTheory.overOpToIciOp` and
  `CategoryTheory.iciOpEquivalenceOverOp`: the two functors between `(Set.Ici i)ᵒᵖ` and the
  slice of `Iᵒᵖ` over `op i`, and the equivalence of categories they form.

## Implementation notes

The stages above `i` are presented as the subtype `Set.Ici i`; its `Preorder` instance is the
one induced on a subtype, nonemptiness is `Set.nonempty_Ici_subtype`, and
`Set.Ici.instIsDirectedOrder` records that directedness is inherited from the ambient preorder.

Both `(Set.Ici i)ᵒᵖ` and `Over (op i)` are thin, so every coherence condition in the
equivalence between them is an instance of `Subsingleton.elim`; the unit and counit are
identities because an object of `Over (op i)` is reconstructed from its source and the
inequality underlying its structure morphism up to definitional equality only.

A limit-Noetherian situation is produced from the chart system rather than transported from a
preexisting one, because the chart system is a bare diagram with a limit cone and not itself a
situation: what is transported is its limiting cone, by
`CategoryTheory.Limits.IsLimit.whiskerEquivalence`.

Noetherianity of the individual charts is a hypothesis of
`AlgebraicGeometry.Space.NoetherianLimitSystem.chartSituation` rather than being derived
inside it, so that the construction does not depend on the chosen point of the stage being
étale; `AlgebraicGeometry.Space.NoetherianLimitSystem.isNoetherian_chart` discharges it in the
étale case. There local Noetherianity comes from
`AlgebraicGeometry.Space.exists_atlas_iff_forall_etale`, which turns Noetherianity of the stage
into local Noetherianity of every scheme étale over it, and quasi-compactness comes from the
chart being affine. Étaleness of the chart of a later stage is étaleness of the chosen point of
`B_i` base changed along the transition morphism, which is
`AlgebraicGeometry.Space.presheaf_of_isPullback`.

The limit of a chart system needs the slice `Over (op i)` to have fewer objects than the
cofinality of the site's size cutoff, which
`AlgebraicGeometry.Space.AffineChartSystem.limitBridge` asks for as two bounds, on the objects
and on the hom types of the index category. The second is automatic here: the hom types of a
preorder are subsingletons, so they are smaller than `ℵ₀`, which is below the cutoff's
cofinality. Only the bound on the index type itself survives into
`AlgebraicGeometry.Space.NoetherianLimitSystem.chartLimitBridge`.

The chart system sees the limit of the system of presheaves formed by
`CategoryTheory.Limits.limit`, whereas a Noetherian limit system carries a chosen limiting
cone; `AlgebraicGeometry.Space.NoetherianLimitSystem.limitIso` mediates, and the fibre product
statement is transported along it.

## References

* [Stacks Project, Tag 0CP6](https://stacks.math.columbia.edu/tag/0CP6)
* [Stacks Project, Tag 0CP9](https://stacks.math.columbia.edu/tag/0CP9)
* [Stacks Project, Tag 0CNM](https://stacks.math.columbia.edu/tag/0CNM)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 03E8](https://stacks.math.columbia.edu/tag/03E8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Cardinal

universe v u

/-! ### The stages above an index -/

/-- The elements of a directed preorder above a given one are again directed: an upper bound
of two of them in the ambient preorder lies above the given element. -/
instance Set.Ici.instIsDirectedOrder {I : Type v} [Preorder I] [IsDirectedOrder I] (i : I) :
    IsDirectedOrder (Set.Ici i) where
  directed a b := by
    obtain ⟨c, hac, hbc⟩ := exists_ge_ge a.1 b.1
    exact ⟨⟨c, a.2.trans hac⟩, hac, hbc⟩

/-! ### The index equivalence -/

namespace CategoryTheory

variable {I : Type v} [Preorder I]

/-- The stages above `i`, read as the slice of `Iᵒᵖ` over `op i`: an element `i' ≥ i` is sent
to the morphism `op i' ⟶ op i` of the inequality `i ≤ i'`. -/
def iciOpToOverOp (i : I) : (Set.Ici i)ᵒᵖ ⥤ Over (op i) where
  obj j := Over.mk (homOfLE j.unop.property).op
  map f := Over.homMk (homOfLE (show _ ≤ _ from leOfHom f.unop)).op (Subsingleton.elim _ _)
  map_id _ := Over.OverMorphism.ext (Subsingleton.elim _ _)
  map_comp _ _ := Over.OverMorphism.ext (Subsingleton.elim _ _)

/-- The slice of `Iᵒᵖ` over `op i`, read as the stages above `i`: an object of the slice is a
stage together with a morphism to `op i`, that is, with an inequality `i ≤ ·`. -/
def overOpToIciOp (i : I) : Over (op i) ⥤ (Set.Ici i)ᵒᵖ where
  obj j := op ⟨j.left.unop, leOfHom j.hom.unop⟩
  map f := (homOfLE (show (⟨_, _⟩ : Set.Ici i) ≤ ⟨_, _⟩ from leOfHom f.left.unop)).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The stages above `i` are the slice of `Iᵒᵖ` over `op i`: a morphism `op i' ⟶ op i` of `Iᵒᵖ`
is exactly an inequality `i ≤ i'`, and both categories are thin. -/
def iciOpEquivalenceOverOp (i : I) : (Set.Ici i)ᵒᵖ ≌ Over (op i) where
  functor := iciOpToOverOp i
  inverse := overOpToIciOp i
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ Subsingleton.elim _ _
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    Over.OverMorphism.ext (Subsingleton.elim _ _)

/-- The functor of `CategoryTheory.iciOpEquivalenceOverOp i` is
`CategoryTheory.iciOpToOverOp i`. -/
@[simp]
lemma iciOpEquivalenceOverOp_functor (i : I) :
    (iciOpEquivalenceOverOp i).functor = iciOpToOverOp i :=
  rfl

end CategoryTheory

end
