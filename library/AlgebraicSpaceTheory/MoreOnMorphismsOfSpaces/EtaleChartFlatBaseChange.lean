/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/EtaleChartFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CartesianEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource

/-!
# Flat base change of étale-local properties

A property of morphisms of schemes that is étale local on source and target and stable under flat
base change defines a property of morphisms of algebraic spaces that is stable under flat base
change.

## Main results

* `isEtaleLocalOnSourceAndTarget_of_flat`: a criterion for a property to be étale local on source
  and target.
* `Space.holdsOnEveryEtaleChart_of_isPullback_of_isFlat`: flat base change.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 04R2, 0AMM
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A property of morphisms of schemes that is étale local on the source, stable under composition
with an étale morphism on the target and stable under flat base change is étale local on source and
target. -/
theorem isEtaleLocalOnSourceAndTarget_of_flat (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource Scheme.etalePrecoverage] [P.RespectsRight (@Etale.{u})]
    (hP : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [Flat g], P f → P (pullback.snd f g)) :
    IsEtaleLocalOnSourceAndTarget P where
  precomp := respectsLeft_etale_of_isLocalAtSource P
  pullbackSnd_of_etale f hf g _ := hP f g hf
  iff_forall_exists_etale_neighborhood {X Y} f := by
    refine ⟨fun hf x ↦ ⟨X, Y, 𝟙 X, 𝟙 Y, f, x, inferInstance, inferInstance, by simp, by simp, hf⟩,
      fun h ↦ ?_⟩
    choose U V a b k u ha hb hu hcomm hk using h
    refine MorphismProperty.IsLocalAtSource.of_forall_comp
      (ofArrows_mem_etalePrecoverage_iff.mpr ⟨fun x ↦ ⟨x, u x, hu x⟩, ha⟩) ?_
    rintro W g ⟨x⟩
    rw [← hcomm x]
    exact MorphismProperty.RespectsRight.postcomp (Q := @Etale) (b x) (hb x) (k x) (hk x)

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `P` be étale local on source and target and stable under flat base change.  If `P` holds on
every étale chart of `g : Y ⟶ Z`, then it holds on every étale chart of the base change of `g`
along a flat morphism `f : X ⟶ Z` of algebraic spaces. -/
theorem holdsOnEveryEtaleChart_of_isPullback_of_isFlat {P : MorphismProperty Scheme.{u}}
    (hP : IsEtaleLocalOnSourceAndTarget P)
    (hbc : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [Flat g], P f → P (pullback.snd f g))
    {X Y Y' Z : AlgebraicSpaces B S hS} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
    (sq : IsPullback f' g' g f) (hf : IsFlat B S hS f.hom)
    (hg : HoldsOnEveryEtaleChart B S hS P g.hom) : HoldsOnEveryEtaleChart B S hS P g'.hom := by
  obtain ⟨U, V, U', V', h, k, r, h', a, b, a', b', hsq, hh, hk, hh', -, ha, hb, ha', hb', hs⟩ :=
    exists_etale_charts_of_isPullback B S hS g f (AlgebraicSpaces.isPullback_hom B S hS sq)
  have : Flat ((BigFppfOver.toScheme B S hS).map k) := hf V' V b' b k hb' hb hk
  refine (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS P hP Y'.property X.property _).mpr
    ⟨U', V', a', b', h', ha', hb', hs, hh', ?_⟩
  rw [← hsq.isoPullback_hom_snd]
  exact hP.precomp.precomp _ inferInstance _ (hbc _ _ (hg U V a b h ha hb hh))

end Space

end AlgebraicGeometry
