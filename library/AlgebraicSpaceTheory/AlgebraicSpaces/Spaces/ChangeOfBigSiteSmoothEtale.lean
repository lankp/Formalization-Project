/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSiteSmoothEtale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteAtlas
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteEssentialImage
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.ChangeBigSiteGroupoid
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartSquares
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# Étale morphisms of algebraic spaces on a larger big fppf site

Let a big fppf site containing `S` be contained in a larger one.  The inverse image takes a
square of étale charts of a morphism of algebraic spaces over `S` to a square of étale charts by the
same morphism of schemes.

## Main results

* `AlgebraicGeometry.changeBigSite_holdsOnSurjectiveEtaleChart`: a property of morphisms of schemes
  that holds on the étale charts of `f` holds on a surjective étale chart of the inverse image of
  `f`.
* `AlgebraicGeometry.changeBigSite_isEtale`: the inverse image of an étale morphism is étale.

## References

* [Stacks Project, Tag 03FP](https://stacks.math.columbia.edu/tag/03FP)
* [Stacks Project, Tag 03FR](https://stacks.math.columbia.edu/tag/03FR)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S)

/-- If a property of morphisms of schemes holds on every étale chart of a morphism `f` of algebraic
spaces over `S`, then it holds on a surjective étale chart of the inverse image of `f`. -/
theorem changeBigSite_holdsOnSurjectiveEtaleChart {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (P : MorphismProperty Scheme.{u}) (hf : Space.HoldsOnEveryEtaleChart B S hS P f.hom) :
    Space.HoldsOnSurjectiveEtaleChart B' S (largerContains h hS) P
      ((changeBigSite B B' h S hS).map f).hom := by
  obtain ⟨V, q, hqs, hqe⟩ := Y.property.exists_atlas
  obtain ⟨U, p, a, hw, hps, hpe⟩ := Space.exists_surjective_etale_presentation_lift B S hS
    X.property Y.property f.hom V q hqs hqe
  have hp := presheaf_surjective_and_etale_sheafPullbackChart (h := h) X.property hps hpe
  exact ⟨_, _, _, _, _, hp.2,
    (presheaf_surjective_and_etale_sheafPullbackChart (h := h) Y.property hqs hqe).2, hp.1,
    (sheafPullbackChart_map_comp Y.property a q).symm.trans ((congrArg _ hw.symm).trans
      (sheafPullbackChart_comp X.property Y.property p f.hom)), hf U V p q a hpe hqe hw.symm⟩

/-- The inverse image of an étale morphism of algebraic spaces over `S` is étale. -/
theorem changeBigSite_isEtale {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : Space.IsEtale B S hS f.hom) :
    Space.IsEtale B' S (largerContains h hS) ((changeBigSite B B' h S hS).map f).hom := by
  obtain ⟨U, V, p, q, a, hp, hq, hps, hw, ha⟩ :=
    changeBigSite_holdsOnSurjectiveEtaleChart B B' h S hS f _
      ((Space.isEtale_iff_holdsOnEveryEtaleChart B S hS X.property Y.property f.hom).mp hf)
  exact (Space.isEtale_iff_exists_etale_chart_square B' S (largerContains h hS)
    ((changeBigSite B B' h S hS).obj X).property ((changeBigSite B B' h S hS).obj Y).property
    ((changeBigSite B B' h S hS).map f).hom).mpr ⟨U, V, p, q, a, hw.symm, hps, hp, hq, ha⟩

end AlgebraicGeometry
