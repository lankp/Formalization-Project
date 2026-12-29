/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteDirectImageChartFiniteness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteDirectImageChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineBaseChangeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteCriteria

/-!
# Finiteness of the sections of a direct image along a finite morphism

Let `f : X ⟶ Y` be a finite morphism of algebraic spaces over a scheme `S` contained in a big
fppf site `B`, let `𝓕` be a coherent `𝒪_X`-module on the small étale site of `X`, and let `A` be
an étale scheme chart of `Y` whose underlying scheme is affine. The sections `(f_*𝓕)(A)` form a
finite module over the ring `𝒪_Y(A)` of regular functions on that chart. This is the étale-site
form of [Stacks, Tag 01Y6].

## Main definitions

* `AlgebraicGeometry.Space.smallBaseChangeChartRingHom`: the ring homomorphism
  `𝒪_Y(A) ⟶ 𝒪_X(A ×_Y X)` given by pullback of regular functions along the cartesian
  projection.

## Main results

* `AlgebraicGeometry.Space.finite_smallBaseChangeChartRingHom`: for a finite `f` and an affine
  chart `A` of `Y`, the chart-level structure map `𝒪_Y(A) ⟶ 𝒪_X(A ×_Y X)` is module-finite.

## References

* [Stacks Project, Tag 07UH](https://stacks.math.columbia.edu/tag/07UH)
* [Stacks Project, Tag 01Y6](https://stacks.math.columbia.edu/tag/01Y6)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- The structure map of small-chart base change on sections over an étale chart `A` of `Y`:
the ring homomorphism `𝒪_Y(A) ⟶ 𝒪_X(A ×_Y X)` given by pullback of regular functions along
the cartesian projection. -/
noncomputable abbrev smallBaseChangeChartRingHom (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (A : SmallEtale B S hS Y.1) :
    chartRing B S hS Y.1 Y.2 A →+*
      chartRing B S hS X.1 X.2 ((smallBaseChange B S hS f hrep).obj A) :=
  ((smallBaseChangeSharp B S hS f hrep).hom.app (op A)).hom

/-- The chart-level structure map is pullback of regular functions along the cartesian
projection of the representing square. -/
theorem smallBaseChangeChartRingHom_eq (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (A : SmallEtale B S hS Y.1) :
    smallBaseChangeChartRingHom B S hS f hrep A =
      ((BigFppfOver.toScheme B S hS).map (hrep.snd A.1.hom)).appTop.hom := by
  rw [← Scheme.Γ_map_op]
  rfl

/-- The chart-level structure map of a finite morphism is module-finite: for a finite morphism
`f : X ⟶ Y` of algebraic spaces and an étale chart `A` of `Y` whose underlying scheme is affine,
the ring `𝒪_X(A ×_Y X)` is a finite `𝒪_Y(A)`-module. -/
theorem finite_smallBaseChangeChartRingHom (f : X ⟶ Y) (hf : IsFinite B S hS f.hom)
    (hrep : yoneda.relativelyRepresentable f.hom) (A : SmallEtale B S hS Y.1)
    (hA : IsAffine (chartScheme A)) :
    (smallBaseChangeChartRingHom B S hS f hrep A).Finite := by
  have : _root_.AlgebraicGeometry.IsFinite
      ((BigFppfOver.toScheme B S hS).map (hrep.snd A.1.hom)) :=
    (presheaf_isFinite_of_isFinite f.hom hrep hf).property A.1.hom (hrep.fst A.1.hom)
      (hrep.snd A.1.hom) (hrep.isPullback A.1.hom)
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj A.obj.left) := hA
  rw [smallBaseChangeChartRingHom_eq]
  exact Scheme.Hom.finite_appTop ((BigFppfOver.toScheme B S hS).map (hrep.snd A.1.hom))

end AlgebraicGeometry.Space

end
