/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcompSlice
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InvertibleDerivedCharts

/-!
# Shifts of invertible modules along étale morphisms

Let `f : Y ⟶ X` be an étale morphism of algebraic spaces and `E` an object of `D(𝒪_X)`.  The
restriction of `Lf^*E` to an étale chart of `Y` is the restriction of `E` to the composite chart of
`X`.  So if `Lf^*E` is invertible for the derived tensor product, then `E` is, on a covering of
every étale chart of `X` that factors through `f`, a shift of an invertible module.

## Main definitions

* `AlgebraicGeometry.Space.representedChartDerivedRestrictionPostcompIso`: the restriction of
  `Lf^*E` to an étale chart is the restriction of `E` to the composite chart.

## Main results

* `AlgebraicGeometry.Space.invertibleModuleShiftSieve_smallEtalePostcomp_mem`: if `Lf^*E` is
  invertible, the étale charts of `Y`, read as charts of `X`, are covered by charts on which `E` is
  a shift of an invertible module.

## References

* [Stacks Project, Tag 0FPY](https://stacks.math.columbia.edu/tag/0FPY)
* [Stacks Project, Tag 04M4](https://stacks.math.columbia.edu/tag/04M4)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.Space

universe u

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : AlgebraicSpaces B S hS}

/-- The restriction of `Lf^*K` to an étale chart `d` of `Y` is the restriction of `K` to the
composite chart of `X`, for `f : Y ⟶ X` étale ([Stacks, Tag 0D6D]). -/
def representedChartDerivedRestrictionPostcompIso (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (d : SmallEtale B S hS Y.1) (K : DerivedModules B S hS X.1 X.2) :
    (representedChartDerivedRestriction B S hS Y.2 d.obj.left d.obj.hom
        (isEtale_chartToSpace B S hS Y d)).obj ((smallEtaleDerivedModulePullback B S hS f).obj K) ≅
      (representedChartDerivedRestriction B S hS X.2
        ((smallEtalePostcomp B S hS f hf).obj d).obj.left
        ((smallEtalePostcomp B S hS f hf).obj d).obj.hom
        (isEtale_chartToSpace B S hS X ((smallEtalePostcomp B S hS f hf).obj d))).obj K :=
  (smallEtaleDerivedModulePullbackIsoEtale B S hS (chartToSpace B S hS Y d)
      (isEtale_chartToSpace B S hS Y d)).symm.app _ ≪≫
    (smallEtaleDerivedModulePullbackCompIso B S hS (chartToSpace B S hS Y d) f).app K ≪≫
    (smallEtaleDerivedModulePullbackIsoEtale B S hS
      (chartToSpace B S hS X ((smallEtalePostcomp B S hS f hf).obj d))
      (isEtale_chartToSpace B S hS X ((smallEtalePostcomp B S hS f hf).obj d))).app K

/-- If `Lf^*E` is a shift of an invertible module on an étale chart `d` of `Y`, then `E` is one on
the composite chart of `X`. -/
theorem IsInvertibleModuleShiftOnChart.smallEtalePostcomp (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    {E : DerivedModules B S hS X.1 X.2} {d : SmallEtale B S hS Y.1}
    (h : IsInvertibleModuleShiftOnChart ((smallEtaleDerivedModulePullback B S hS f).obj E) d) :
    IsInvertibleModuleShiftOnChart E ((Space.smallEtalePostcomp B S hS f hf).obj d) := by
  obtain ⟨n, L, hL, ⟨e⟩⟩ := h
  exact ⟨n, L, hL, ⟨(representedChartDerivedRestrictionPostcompIso f hf d E).symm ≪≫ e⟩⟩

/-- Let `f : Y ⟶ X` be étale and `E` an object of `D(𝒪_X)` with `Lf^*E` invertible for the derived
tensor product.  For every étale chart `d` of `Y`, the composite chart of `X` is covered by étale
charts on which `E` is a shift of an invertible module. -/
theorem invertibleModuleShiftSieve_smallEtalePostcomp_mem (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    {E : DerivedModules B S hS X.1 X.2}
    (h : letI := (smallEtaleDerivedTensorProduct B S hS Y).monoidal
      IsInvertible (C := DerivedModules B S hS Y.1 Y.2)
        ((smallEtaleDerivedModulePullback B S hS f).obj E))
    (d : SmallEtale B S hS Y.1) :
    invertibleModuleShiftSieve E ((smallEtalePostcomp B S hS f hf).obj d) ∈
      SmallEtale.topology B S hS X.1 ((smallEtalePostcomp B S hS f hf).obj d) := by
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_
    ((SmallEtale.coverPreserving_smallEtalePostcomp B S hS f hf).cover_preserve
      ((isInvertible_iff_invertibleModuleShiftSieve_mem _).1 h d))
  rintro c' _ ⟨d', _, k, hd', -⟩
  exact (IsInvertibleModuleShiftOnChart.smallEtalePostcomp f hf hd').of_hom k

end AlgebraicGeometry.Space
