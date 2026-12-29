/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteFlatQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import SchemeTheory.GroupoidSchemes.Basic
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Global quotients of finite locally free equivalence relations

A *finite flat quotient* of a groupoid scheme over a base scheme `S` is a scheme over `S`
together with a surjective finite locally free morphism from the object scheme whose kernel
pair is the given pair of source and target maps and which represents the fppf quotient sheaf
of the associated pre-relation.

## Main definitions

* `DCAG.Groupoids.FiniteFlatQuotient` packages a quotient scheme, its quotient map, and
  their universal properties.

## References

* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Groupoids

/-- A scheme quotient of a groupoid scheme over `S`, with its surjective finite locally free
quotient map, kernel-pair square, and fppf sheaf universal property. -/
structure FiniteFlatQuotient {S : Scheme.{u}} (G : GroupoidScheme S) where
  /-- The quotient scheme over `S`. -/
  space : Over S
  /-- The quotient map. -/
  quotientMap : G.objects ⟶ space
  /-- The quotient map is finite locally free. -/
  finiteLocallyFree : DCAG.Morphisms.IsFiniteLocallyFree quotientMap.left
  /-- The quotient projection is surjective. -/
  surjective : Surjective quotientMap.left
  /-- The given arrows form the kernel pair of the quotient map. -/
  kernelPair : IsPullback G.target G.source quotientMap quotientMap
  /-- On each sufficiently large big fppf site, the quotient sheaf is naturally represented by
  `space`, compatibly with `quotientMap`. -/
  represents : ∀ (B : BigFppfSite.{u}) (hS : B.Contains S)
      (_hU : B.Contains G.objects.left) (_hR : B.Contains G.arrows.left)
      (_hM : B.Contains space.left),
    let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
    let J := BigFppfOver.topology B S hS
    let j : PreRelation G.arrows G.objects :=
      prod.lift G.target G.source
    let P := quotientPresheaf F j ⋙ uliftFunctor.{u + 1}
    ∃ e : sheafify J P ≅ points F space ⋙ uliftFunctor.{u + 1},
      Functor.whiskerRight (toQuotientPresheaf F j) uliftFunctor ≫
        toSheafify J P ≫ e.hom =
          Functor.whiskerRight (F.op.whiskerLeft (yoneda.map quotientMap)) uliftFunctor

end DCAG.Groupoids

end
