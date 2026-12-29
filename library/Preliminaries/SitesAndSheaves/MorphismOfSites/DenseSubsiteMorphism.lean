/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/MorphismOfSites/DenseSubsiteMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Preliminaries.SitesAndSheaves.MorphismOfSites
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs

/-!
# An equivalence of sites is a morphism of sites, and the two morphism-of-sites conditions

`IsMorphismOfSites.{w} F J K` of Stacks 00X1 asks a continuous functor `F : (C, J) ⥤ (D, K)`
for a left exact left adjoint of the direct image on sheaves of sets, at independent object and
morphism universes.  `CategoryTheory.Functor.IsMorphismOfSites` is the same condition written
for two sites whose objects and morphisms share a universe, phrased directly about Mathlib's
chosen `CategoryTheory.Functor.sheafPullback`.  The passage from the small condition to the
general one is `CategoryTheory.Functor.IsMorphismOfSites.toIsMorphismOfSites`; this file adds
the converse, and the one source of morphisms of sites that the general condition has and the
small one cannot express conveniently: a *dense subsite inclusion*, in particular either
direction of an equivalence of sites.

The dense-subsite case is immediate from Mathlib: for `F.IsDenseSubsite J K` the direct image
`F.sheafPushforwardContinuous A J K` is an equivalence of categories of sheaves, so it has a
left adjoint, namely its inverse, and an inverse of an equivalence preserves all limits.  No
exactness has to be checked by hand.

## Main results

* `IsMorphismOfSites.ofIsDenseSubsite`: **a dense subsite inclusion is a morphism of sites**,
  at independent universes.  Applied to the two functors of an equivalence of sites it says
  that an equivalence of sites is a morphism of sites in both directions.

## References

* [Stacks Project, Tag 00X1](https://stacks.math.columbia.edu/tag/00X1)
* [Stacks Project, Tag 03CB](https://stacks.math.columbia.edu/tag/03CB)
* [Stacks Project, Tag 03CH](https://stacks.math.columbia.edu/tag/03CH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u₁ v₁ u₂ v₂

section DenseSubsite

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (F : C ⥤ D)

/-- **A dense subsite inclusion is a morphism of sites.** If `F` exhibits `(C, J)` as a dense
subsite of `(D, K)` then the direct image on sheaves of sets is an equivalence of categories,
so its inverse is a left adjoint of it and preserves all limits, in particular finite ones.

Applied to the two functors of an equivalence of sites — both of which are dense subsite
inclusions — this says that an equivalence of sites is a morphism of sites in either
direction. -/
public theorem IsMorphismOfSites.ofIsDenseSubsite [F.IsContinuous J K] [F.IsDenseSubsite J K]
    [∀ X : Dᵒᵖ, HasLimitsOfShape (StructuredArrow X F.op) (Type w)] :
    IsMorphismOfSites.{w} F J K :=
  { __ := ‹F.IsContinuous J K›
    hasExactLeftAdjoint :=
      ⟨(F.sheafPushforwardContinuous (Type w) J K).inv,
        ⟨(F.sheafPushforwardContinuous (Type w) J K).asEquivalence.symm.toAdjunction⟩,
        inferInstance⟩ }

end DenseSubsite

end
