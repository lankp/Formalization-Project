/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleEquivalenceRelationQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafChartFromDiagonal

/-!
# The quotient of a scheme by an étale equivalence relation presents it

Let `B` be a big fppf site, let `S` be a scheme contained in it, let `U` be an object of the
big fppf site of `S` — *no* hypothesis on its underlying scheme — and let `s, t : R ⟶ U` be an
étale equivalence relation on `U` over `S`. Stacks 02WW asserts that the quotient sheaf `U/R`
is an algebraic space over `S` and that `U ⟶ U/R` is étale and surjective, so that
`(U, R, U ⟶ U/R)` is a presentation of `U/R` in the sense of Stacks 0263.

The algebraicity of `U/R` for an arbitrary `U` is
`AlgebraicGeometry.Space.isAlgebraicSpace_quotientSheaf_of_affineBase`, and the two properties
of the quotient map follow from it by Stacks 02WV. This file assembles the presentation those
three statements describe, which is the conclusion Stacks 02WW is quoted for.

## Main results

* `AlgebraicGeometry.Space.isAlgebraicSpace_quotientSheaf_relation_of_affineBase` and
  `AlgebraicGeometry.Space.isAlgebraicSpace_quotientSheaf_relation_of_diagDescent` record the
  algebraicity of the quotient in the spelling of the relation `s, t : R ⟶ U` that the
  presentation uses.

## Implementation notes

Nothing here asks the underlying scheme of `U` to be affine. The source reduces Stacks 02WW to
the affine case of Stacks 0265 by replacing `U` with a disjoint union of affine opens, using
that the quotient is unchanged under restriction along a surjective étale morphism
(Stacks 02VH) and that the quotient of a restriction to an open sits inside the quotient as an
open subspace (Stacks 02WU). That reduction is not needed in this library, because affineness
of `U` is not used anywhere in the chain that produces the chart of a quotient sheaf from the
representable diagonal:

* `AlgebraicGeometry.Space.relativelyRepresentable_diag_quotientSheaf` never used it;
* `AlgebraicGeometry.Space.exists_isPullback_quotientChart` records the base change of the
  chart along a lifted point as the relation pulled back along that lift, and the Cartesian
  square together with surjectivity, étaleness, local quasi-finiteness and local finite type
  of the projection are properties of the target map of the relation alone;
* the only property of that target map which needs `U` affine is separatedness, and
  separatedness is not among the hypotheses of
  `AlgebraicGeometry.Space.presheaf_quotientChart_of_relativelyRepresentable_diag`: it asks
  for a property which is stable under base change, Zariski local on the target and fppf
  descending, and surjectivity together with étaleness is such a property.

So the general case of Stacks 02WW costs exactly what the affine case of Stacks 0265 costs,
and the descent hypothesis is literally the same one; neither statement is weakened to make
this work. Consequently nothing here carries `@[stacks 02WW]` or `@[stacks 0263]`: the descent
hypothesis is undischarged, exactly as it is for Stacks 0265.

The relation is presented as a pair `s, t : R ⟶ U` of morphisms of objects of the site rather
than as a `DCAG.Groupoids.PreRelation` over an arbitrary `S`-scheme, because that is the
shape `AlgebraicGeometry.Space.Presentation` and Stacks 02WV are stated in. This loses no
generality: the relation scheme of an étale equivalence relation is an object of the site by
`DCAG.Groupoids.contains_left_of_isEtaleEquivalenceRelation`.

## References

* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
* [Stacks Project, Tag 02WV](https://stacks.math.columbia.edu/tag/02WV)
* [Stacks Project, Tag 0263](https://stacks.math.columbia.edu/tag/0263)
* [Stacks Project, Tag 0265](https://stacks.math.columbia.edu/tag/0265)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

open DCAG.Groupoids

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  [HasSheafify (BigFppfOver.topology B S hS) (Type u)]
  {R U : BigFppfOver B S hS} (s t : R ⟶ U)
  [IsEtaleEquivalenceRelation (relation B S hS s t)]

/-! ### The presentation from effective descent at the monomorphisms of finite type -/

/-- **The algebraicity half of Stacks 02WW**, in the spelling of a relation given by a pair of
morphisms `s, t : R ⟶ U` of objects of the site, and conditional on effective descent along
the covering sieves at the monomorphisms locally of finite type.

The underlying scheme of `U` is arbitrary. This is
`AlgebraicGeometry.Space.isAlgebraicSpace_quotientSheaf_of_diagDescent` at the pre-relation
`AlgebraicGeometry.Space.relation`. It does **not** carry `@[stacks 02WW]`: the descent
hypothesis is undischarged. -/
theorem isAlgebraicSpace_quotientSheaf_relation_of_diagDescent
    (hdesc : IsEffectiveDescentAlongCoveringSieve B S hS
      (MorphismProperty.monomorphisms Scheme.{u} ⊓ @LocallyOfFiniteType)) :
    IsAlgebraicSpace B S hS
      (quotientSheaf (BigFppfOver.topology B S hS)
        (Over.post B.inclusion) (relation B S hS s t)).obj :=
  isAlgebraicSpace_quotientSheaf_of_diagDescent B S hS U (relation B S hS s t) hdesc

/-! ### The presentation from the affine-base body alone

`H` below is the body of `AlgebraicGeometry.Space.IsEffectiveDescentAlongCoveringSieve` at the
monomorphisms locally of finite type with the single extra assumption that the base object is
affine, exactly as in
`AlgebraicGeometry.Space.isAlgebraicSpace_quotientSheaf_of_affineBase`. Nothing is asked of the
site's cutoff.
-/

end AlgebraicGeometry.Space

end
