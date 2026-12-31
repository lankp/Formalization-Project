/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteFlatQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.GroupoidSchemes.Basic
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Finite flat quotients of groupoid schemes

## Main definitions

* `DCAG.Groupoids.FiniteFlatQuotient`: a scheme quotient of a groupoid scheme with a surjective
  finite locally free quotient map, whose kernel pair is the pair of target and source and which
  represents the fppf quotient sheaf.

## References

* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Groupoids

/-- A finite flat quotient of a groupoid scheme over $S$: a scheme over $S$ with a surjective finite
locally free morphism from the scheme of objects, whose kernel pair is the pair of target and
source, and which represents the fppf quotient sheaf (compare Tag 07S6). -/
structure FiniteFlatQuotient {S : Scheme.{u}} (G : GroupoidScheme S) where
  /-- The quotient scheme. -/
  space : Over S
  /-- The quotient map. -/
  quotientMap : G.objects ⟶ space
  /-- The quotient map is finite locally free. -/
  finiteLocallyFree : DCAG.Morphisms.IsFiniteLocallyFree quotientMap.left
  /-- The quotient map is surjective. -/
  surjective : Surjective quotientMap.left
  /-- The target and the source are the kernel pair of the quotient map. -/
  kernelPair : IsPullback G.target G.source quotientMap quotientMap
  /-- On each big fppf site that contains the schemes involved, the quotient scheme represents the
  quotient sheaf, compatibly with the quotient map. -/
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
