/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/RestrictionQuotientImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictedQuotientOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat

/-!
# The quotient of a restriction is an open subsheaf of the quotient

Let `(U, R, s, t, c)` be a groupoid scheme over `S` whose source and target maps are finite
locally free and whose associated pre-relation `j = (t, s)` is an equivalence relation, and let
`g : U' ⟶ U` be an open immersion of schemes over `S`. Then the induced map of fppf quotient
sheaves `U'/R' ⟶ U/R` is representable by open immersions.

## Main results

* `AlgebraicGeometry.groupoidSource_surjective` and
  `AlgebraicGeometry.groupoidTarget_surjective`: the source and target maps of *any* groupoid
  scheme are surjective, the identity being a section of both.
* `AlgebraicGeometry.groupoidPreRelation_isEquivalenceRelation`: the pre-relation of a groupoid
  scheme whose target and source maps are an equivalence relation is itself one, in the sense
  of its own two projections.
* `AlgebraicGeometry.Space.isOpenImmersion_restrictedQuotientMap_of_groupoid`: the map of fppf
  quotient sheaves induced by restricting the pre-relation of such a groupoid scheme along an
  open immersion is representable by open immersions.

## References

* [Stacks Project, Tag 0231](https://stacks.math.columbia.edu/tag/0231)
* [Stacks Project, Tag 0232](https://stacks.math.columbia.edu/tag/0232)
* [Stacks Project, Tag 02KB](https://stacks.math.columbia.edu/tag/02KB)
* [Stacks Project, Tag 02WU](https://stacks.math.columbia.edu/tag/02WU)
* [Stacks Project, Tag 03BM](https://stacks.math.columbia.edu/tag/03BM)
* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids DCAG.Morphisms

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}} (G : GroupoidScheme S)

/-! ### The endpoints of a groupoid scheme are surjective -/

/-- A morphism with a section is surjective. -/
private theorem surjective_of_comp_eq_id {X Y : Scheme.{u}} (s : X ⟶ Y) (f : Y ⟶ X)
    (h : s ≫ f = 𝟙 X) : Surjective f := by
  have : Surjective (s ≫ f) := by rw [h]; infer_instance
  exact Surjective.of_comp s f

/-- The source map of a groupoid scheme is surjective: the identity is a section of it. -/
theorem groupoidSource_surjective : Surjective G.source.left :=
  surjective_of_comp_eq_id _ _ (DCAG.Groupoids.identity_left_comp_source_left G)

/-- The target map of a groupoid scheme is surjective: the identity is a section of it. -/
theorem groupoidTarget_surjective : Surjective G.target.left :=
  surjective_of_comp_eq_id _ _ (DCAG.Groupoids.identity_left_comp_target_left G)

/-! ### The pre-relation of a groupoid scheme, as an equivalence relation -/

/-- If the target and source maps of a groupoid scheme are an equivalence relation, so are the
projections of its pre-relation. -/
theorem groupoidPreRelation_isEquivalenceRelation
    [IsEquivalenceRelation G.target G.source] :
    IsEquivalenceRelation (PreRelation.target (groupoidPreRelation G))
      (PreRelation.source (groupoidPreRelation G)) := by
  rw [GroupoidScheme.groupoidPreRelation_target, GroupoidScheme.groupoidPreRelation_source]
  infer_instance

/-! ### The quotient of a restriction -/

namespace Space

/-- For a groupoid scheme whose source
and target maps are finite locally free and whose target and source maps are an equivalence
relation, and for an open immersion `g` into its objects, the induced map of fppf quotient
sheaves from the quotient of the restricted pre-relation to the quotient of the pre-relation
is representable by open immersions. -/
theorem isOpenImmersion_restrictedQuotientMap_of_groupoid
    (B : BigFppfSite.{u}) (hS : B.Contains S)
    {U' : Over S} (g : U' ⟶ G.objects)
    [IsEquivalenceRelation G.target G.source]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    [AlgebraicGeometry.IsOpenImmersion g.left] :
    IsOpenImmersion B S hS
      (restrictQuotientSheafMap (BigFppfOver.topology B S hS)
        (Over.post (X := B.obj hS) B.inclusion) (groupoidPreRelation G) g).hom := by
  have := groupoidPreRelation_isEquivalenceRelation G
  have hsrc := GroupoidScheme.groupoidPreRelation_source G
  have htgt := GroupoidScheme.groupoidPreRelation_target G
  have hS' := (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    G.source.left).mp inferInstance
  have hT' := (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    G.target.left).mp inferInstance
  refine isOpenImmersion_restrictedQuotientMap B hS (groupoidPreRelation G) g ?_ ?_ ?_ ?_ ?_ ?_
    inferInstance inferInstance
  · rw [hsrc]; exact groupoidSource_surjective G
  · rw [htgt]; exact groupoidTarget_surjective G
  · rw [hsrc]; exact hS'.2.1
  · rw [htgt]; exact hT'.2.1
  · rw [hsrc]; exact hS'.2.2
  · rw [htgt]; exact hT'.2.2

end Space

end AlgebraicGeometry

end
