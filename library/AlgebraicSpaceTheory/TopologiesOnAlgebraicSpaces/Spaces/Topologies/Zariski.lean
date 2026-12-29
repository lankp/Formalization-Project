/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/Zariski.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOfPullback
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FormallySmooth.EtaleCovering
public import Preliminaries.Tags.StacksAttribute

/-!
# The Zariski topology on algebraic spaces

A *Zariski covering* of an algebraic space over a scheme `S` is a family of open immersions
whose images together contain every point of the target. Such families are the coverings of
the Zariski topology on the category of algebraic spaces over `S`: an isomorphism is a
covering, a covering of each member of a covering composes to a covering, the base change of
a covering along any morphism into its target is a covering, and every Zariski covering is in
particular an étale covering.

## Main definitions

* `AlgebraicGeometry.Space.IsZariskiCovering` says that a family of morphisms of algebraic
  spaces is a Zariski covering of its common target.

## Main results

* `AlgebraicGeometry.Space.isEtaleCovering_of_isZariskiCovering`: a Zariski covering of
  algebraic spaces is an étale covering.

## Implementation notes

The two clauses of the definition say that every member of the family is an open immersion
in the sense of `AlgebraicGeometry.Space.IsOpenImmersion`, and that the induced maps on
`AlgebraicGeometry.Space.points` are jointly surjective. Joint surjectivity is written in
pointwise form rather than as an equality of sets, which lets a client use a covering by
naming a member and a preimage of a given point.

The definition is stated for families of presheaves on the big fppf site of `S`, so that it
is available before the algebraic-space axioms have been checked; on algebraic spaces it is
the source definition. Only `AlgebraicGeometry.Space.isEtaleCovering_of_isZariskiCovering`
needs those axioms, because they are fields of
`AlgebraicGeometry.Space.IsEtaleCovering`, which it supplies from its hypotheses.

The indexing type of a covering, and of the family of coverings used for the composition,
are arbitrary types in their own universes; the composite family is indexed by the dependent
sum.

The base-change clause is stated for the fibre products of presheaves,
`CategoryTheory.Limits.pullback`, and their first projections, keeping the same index type.
Its open-immersion clause is base-change stability of a relative morphism property, and its
joint-surjectivity clause is Stacks 03H4 in the presheaf form
`AlgebraicGeometry.Space.exists_point_of_isPullback_presheaf`: a point of the new base and a
point of a member of the family with the same image amalgamate to a point of the fibre
product. Neither step uses the algebraic-space axioms, so the clause holds at the same
generality as the definition.

## References

* [Stacks Project, Tag 041G](https://stacks.math.columbia.edu/tag/041G)
* [Stacks Project, Tag 041H](https://stacks.math.columbia.edu/tag/041H)
* [Stacks Project, Tag 0DF1](https://stacks.math.columbia.edu/tag/0DF1)
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.Space

/-- **Stacks 041G.** A family of open immersions whose images cover every point of the
target. -/
@[stacks 041G]
abbrev IsZariskiCovering (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (I : Type v) (Xᵢ : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (f : ∀ i, Xᵢ i ⟶ X) : Prop :=
  (∀ i, IsOpenImmersion B S hS (f i)) ∧
    (∀ x : points B S hS X,
      ∃ i : I, ∃ y : points B S hS (Xᵢ i),
        pointsMap B S hS (Xᵢ i) (f i) y = x)

/-- **Stacks 0DF1.** Every Zariski covering of algebraic spaces is an étale covering. -/
@[stacks 0DF1]
lemma isEtaleCovering_of_isZariskiCovering
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {I : Type v} {Xᵢ : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : ∀ i, Xᵢ i ⟶ X}
    (hX : IsAlgebraicSpace B S hS X)
    (hXᵢ : ∀ i, IsAlgebraicSpace B S hS (Xᵢ i))
    (h : IsZariskiCovering B S hS I Xᵢ f) :
    IsEtaleCovering B S hS Xᵢ f := by
  refine ⟨hX, hXᵢ, ?_, ?_⟩
  · let Q := MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)
    have _ : Q.IsStableUnderComposition :=
      MorphismProperty.IsStableUnderComposition.inverseImage _
    have _ : Q.presheaf.IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition Q
    intro i U φ hφ
    exact MorphismProperty.comp_mem Q.presheaf _ _ hφ
      (MorphismProperty.relative_monotone (F := yoneda)
        (fun _ _ _ hg => @AlgebraicGeometry.Etale.instOfIsOpenImmersion _ _ _ hg) _ (h.1 i))
  · simpa only [Set.eq_univ_iff_forall, Set.mem_iUnion, Set.mem_range] using h.2

end AlgebraicGeometry.Space

end
