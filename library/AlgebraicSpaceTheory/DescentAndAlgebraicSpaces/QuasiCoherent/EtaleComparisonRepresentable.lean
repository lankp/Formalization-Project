/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/EtaleComparisonRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FullyFaithful
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompIsoEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleUnitCompJoin
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompCoherence

/-!
# The compatibility of Stacks 03LU with étale restriction, at representable morphisms

Along an étale morphism of algebraic spaces the inverse image of `𝒪`-modules of Stacks 03LU is
étale restriction, by Stacks 03LW.  Étale restriction composes on the nose while the inverse
image composes only up to the comparison of Stacks 03LU, and the compatibility of the two is
`AlgebraicGeometry.Space.QuasiCoherentDescent.EtaleRestrictionComp` at the pair in question.

The compatibility is **not** available at an arbitrary composable pair of étale morphisms of
algebraic spaces; it is available as soon as both adjunctions of étale restriction along the
composite have the same unit — that is
`AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction_unit`, which holds for a composable
pair of étale morphisms with no representability hypothesis at all.  (This file originally took
that equality from the chart projection of a section of a direct image, which exists only at a
representable morphism, and carried the representability hypotheses for it; the hypothesis-free
proof supersedes that route.)  Feeding the equality to
`AlgebraicGeometry.Space.etaleRestrictionComp_of_unit` is all this file does for the
compatibility itself.

The consequence that descent of morphisms consumes is the compatibility at the pairs a family of
étale morphisms needs — the two projections of a pairwise fibre product followed by the two
members.  Those projections are base changes of members of the family, hence relatively
representable as soon as the members are, so a family of relatively representable étale
morphisms satisfies
`AlgebraicGeometry.Space.QuasiCoherentDescent.PairEtaleRestrictionComp` with nothing carried.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleRestrictionComp_of_representable`: **the
  compatibility of Stacks 03LU with étale restriction holds at a composable pair of relatively
  representable étale morphisms.**
* `AlgebraicGeometry.Space.QuasiCoherentDescent.relativelyRepresentable_pairFst` and
  `…_pairSnd`: the two projections of a pairwise fibre product of a family of relatively
  representable morphisms are relatively representable.

## Implementation notes

The first result is *not* a corollary of
`AlgebraicGeometry.Space.modulePullbackCompIsoEtaleRestriction_of_unit`: that theorem's
hypothesis is the equality of units at *every* composable pair of étale morphisms, which is
exactly what is not available.  What is shared with it is
`AlgebraicGeometry.Space.etaleRestrictionComp_of_unit`, the same reading on sections performed
at one fixed pair.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 04W3](https://stacks.math.columbia.edu/tag/04W3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The compatibility of the comparison of Stacks 03LU with étale restriction, at a
composable pair of relatively representable étale morphisms.**  Reading a section of the
iterated inverse image through the comparison of Stacks 03LU is reading it over the two charts
in turn. -/
theorem etaleRestrictionComp_of_representable {C₀ A₀ D₀ : AlgebraicSpaces B S hS}
    (h : D₀ ⟶ A₀) (g : A₀ ⟶ C₀) (hh : IsEtale B S hS h.hom) (hg : IsEtale B S hS g.hom)
    (hhg : IsEtale B S hS (h ≫ g).hom)
    (_hreph : yoneda.relativelyRepresentable h.hom)
    (_hrepg : yoneda.relativelyRepresentable g.hom)
    (_hrephg : yoneda.relativelyRepresentable (h ≫ g).hom) :
    EtaleRestrictionComp B S hS h g hh hg hhg :=
  etaleRestrictionComp_of_unit B S hS h g hh hg hhg
    (etaleModulePullbackCompAdjunction_unit B S hS h g hh hg hhg)

/-- Pullbacks of presheaves on `BigFppfOver B S hS`, given directly: instance search for them
times out under Lean v4.35.0. -/
local instance (priority := high) hasPullback_presheaf_EtaleComparisonRepresentable
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
