/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleTargetModulePullbackComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleTargetModuleFMapRestriction

/-!
# The comparison of a pullback of an étale restriction with the pullback along the composite

Let `a : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` of a big fppf site `B` and
let `p : Y ⟶ Z` be an étale, relatively representable morphism.  For an `𝒪_Z`-module `M` there
is a canonical morphism

`a^*(M|_Y) ⟶ (a ≫ p)^*M`

of `𝒪_X`-modules: its chartwise transpose is the chart component of the unit of the Stacks 03D7
adjunction at `a ≫ p`, restricted to the chart diagrams over `a` by
`AlgebraicGeometry.Space.moduleFMapEtaleRestrict`.  This file constructs it and shows it is an
**isomorphism**, which needs no coherence of the comparisons of Stacks 03LU and 03LW: both sides
are pullbacks of modules, so a morphism out of either is a linear map of sections
(`AlgebraicGeometry.Space.modulePullbackFMapEquiv`), and composition with the comparison is
exactly the restriction of linear maps of sections, which is a bijection.

The consequence drawn here is a case of the chart bijectivity of Stacks 083K with **no
presentation hypothesis**: over a diagram of affine étale charts of `f : X ⟶ Y`, the canonical
base-change comparison of the pullback along the composite

`chartSpace X d.U ⟶ chartSpace Y d.V ⟶ Y`

at the diagram whose chart of the source is the identity chart and whose chart of `Y` is `d.V` is
bijective for every quasi-coherent `M`.  That composite is the structure morphism of the chart
`d.U` followed by `f` (`AlgebraicGeometry.Space.chartSpaceMapOver_comp_chartToSpace`), so what
separates this from the chart bijectivity at `(f, d)` itself is only the identification of the
sections of `(p_U ≫ f)^*M` over the identity chart with the sections of `f^*M` over `d.U` — the
compatibility of Stacks 03LU with Stacks 03LW, which this development does not have.

## Main definitions

* `AlgebraicGeometry.Space.modulePullbackEtaleTargetComparison`: the comparison
  `a^*(M|_Y) ⟶ (a ≫ p)^*M`.

## Main results

* `AlgebraicGeometry.Space.modulePullbackEtaleTargetComparison_chartSection`: **the defining
  property** — the comparison carries the chart section of `a` at a diagram `e` to the chart
  section of `a ≫ p` at the diagram with the chart of `Y` postcomposed with `p`.
* `AlgebraicGeometry.Space.isIso_modulePullbackEtaleTargetComparison`: **the comparison is an
  isomorphism.**

## Implementation notes

The isomorphism is proved by the universal property alone: for every `𝒪_X`-module `N` the map
`u ↦ Θ ≫ u` is conjugate, by the two chartwise transposes, to the restriction of linear maps of
sections, which is bijective; so `Θ` has a right inverse by surjectivity at `N = a^*(M|_Y)` and
that right inverse is a left inverse by injectivity at `N = (a ≫ p)^*M`.

Nothing here raises a compiler limit or disables a linter.

## References

* [Stacks Project, Tag 083K](https://stacks.math.columbia.edu/tag/083K)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS}

section Comparison

variable (a : X ⟶ Y) (p : Y ⟶ Z) (hp : IsEtale B S hS p.hom)
    (hrep : yoneda.relativelyRepresentable p.hom) (M : Modules.{u, u} B S hS Z.1 Z.2)

/-- **The comparison of the pullback of an étale restriction with the pullback along the
composite**: the morphism

`a^*(M|_Y) ⟶ (a ≫ p)^*M`

of `𝒪_X`-modules whose chartwise transpose is the restriction to the chart diagrams over `a` of
the chart component of the unit of the Stacks 03D7 adjunction at `a ≫ p`. -/
noncomputable def modulePullbackEtaleTargetComparison :
    (modulePullback B S hS a).obj ((etaleModulePullback B S hS p hp).obj M) ⟶
      (modulePullback B S hS (a ≫ p)).obj M :=
  (modulePullbackFMapEquiv B S hS a ((modulePullback B S hS (a ≫ p)).obj M)
      ((etaleModulePullback B S hS p hp).obj M)).symm
    (moduleFMapEtaleRestrict B S hS a p hp ((modulePullback B S hS (a ≫ p)).obj M) M
      (modulePullbackChartFMap B S hS (a ≫ p) M))

/-- The chartwise transpose of the comparison is the restricted chart component of the unit. -/
theorem modulePullbackHomFMap_modulePullbackEtaleTargetComparison :
    modulePullbackHomFMap B S hS a ((etaleModulePullback B S hS p hp).obj M)
        ((modulePullback B S hS (a ≫ p)).obj M)
        (modulePullbackEtaleTargetComparison B S hS a p hp M) =
      moduleFMapEtaleRestrict B S hS a p hp ((modulePullback B S hS (a ≫ p)).obj M) M
        (modulePullbackChartFMap B S hS (a ≫ p) M) :=
  (modulePullbackFMapEquiv B S hS a _ _).apply_symm_apply _

/-- **The defining property of the comparison: it carries the chart section of `a` to the chart
section of `a ≫ p`.** -/
theorem modulePullbackEtaleTargetComparison_chartSection
    (e : ChartDiagram B S hS X.1 Y.1 a.hom)
    (s : ((etaleModulePullback B S hS p hp).obj M).val.obj (op e.V)) :
    (modulePullbackEtaleTargetComparison B S hS a p hp M).val.app (op e.U)
        (modulePullbackChartSection B S hS a
          ((etaleModulePullback B S hS p hp).obj M) e s) =
      modulePullbackChartSection B S hS (a ≫ p) M (e.postcompTarget B S hS a p hp) s := by
  refine Eq.trans (congrArg
    (fun w ↦ (modulePullbackEtaleTargetComparison B S hS a p hp M).val.app (op e.U) w)
    (modulePullbackUnitSection_eq_modulePullbackChartSection B S hS a
      ((etaleModulePullback B S hS p hp).obj M) e s).symm) ?_
  refine Eq.trans (modulePullbackHomFMap_app B S hS a
    ((etaleModulePullback B S hS p hp).obj M) ((modulePullback B S hS (a ≫ p)).obj M)
    (modulePullbackEtaleTargetComparison B S hS a p hp M) e s).symm ?_
  refine Eq.trans (congrArg (fun ξ ↦ ModuleFMap.app ξ e s)
    (modulePullbackHomFMap_modulePullbackEtaleTargetComparison B S hS a p hp M)) ?_
  exact modulePullbackChartFMap_app B S hS (a ≫ p) M (e.postcompTarget B S hS a p hp) s

/-- **Composition with the comparison is the restriction of linear maps of sections.**  Both
sides are read on a chart diagram over `a` through
`AlgebraicGeometry.Space.modulePullbackHomFMap_app`, and the defining property of the comparison
identifies them. -/
theorem modulePullbackFMapEquiv_comp_modulePullbackEtaleTargetComparison
    (N : Modules.{u, u} B S hS X.1 X.2) (u : (modulePullback B S hS (a ≫ p)).obj M ⟶ N) :
    modulePullbackFMapEquiv B S hS a N ((etaleModulePullback B S hS p hp).obj M)
        (modulePullbackEtaleTargetComparison B S hS a p hp M ≫ u) =
      moduleFMapEtaleRestrict B S hS a p hp N M
        (modulePullbackFMapEquiv B S hS (a ≫ p) N M u) := by
  refine ModuleFMap.ext B S hS (funext fun e ↦ funext fun s ↦ ?_)
  refine Eq.trans (modulePullbackHomFMap_app B S hS a
    ((etaleModulePullback B S hS p hp).obj M) N
    (modulePullbackEtaleTargetComparison B S hS a p hp M ≫ u) e s) ?_
  refine Eq.trans (comp_val_app_apply B S hS
    (modulePullbackEtaleTargetComparison B S hS a p hp M) u (op e.U)
    (modulePullbackUnitSection B S hS a ((etaleModulePullback B S hS p hp).obj M) e s)) ?_
  have hchart : (modulePullbackEtaleTargetComparison B S hS a p hp M).val.app (op e.U)
        (modulePullbackUnitSection B S hS a ((etaleModulePullback B S hS p hp).obj M) e s) =
      modulePullbackUnitSection B S hS (a ≫ p) M (e.postcompTarget B S hS a p hp) s := by
    rw [modulePullbackUnitSection_eq_modulePullbackChartSection]
    exact (modulePullbackEtaleTargetComparison_chartSection B S hS a p hp M e s).trans
      (modulePullbackUnitSection_eq_modulePullbackChartSection B S hS (a ≫ p) M
        (e.postcompTarget B S hS a p hp) s).symm
  refine Eq.trans (congrArg (fun w ↦ u.val.app (op e.U) w) hchart) ?_
  exact (modulePullbackHomFMap_app B S hS (a ≫ p) M N u
    (e.postcompTarget B S hS a p hp) s).symm

include hrep in
/-- **Composition with the comparison is a bijection on morphisms out of it.**  It is conjugate,
by the two chartwise transposes of Stacks 03D7, to the restriction of linear maps of sections,
which is a bijection by
`AlgebraicGeometry.Space.bijective_moduleFMapEtaleRestrict`. -/
theorem bijective_comp_modulePullbackEtaleTargetComparison
    (N : Modules.{u, u} B S hS X.1 X.2) :
    Function.Bijective (fun u : (modulePullback B S hS (a ≫ p)).obj M ⟶ N ↦
      modulePullbackEtaleTargetComparison B S hS a p hp M ≫ u) := by
  have hR := bijective_moduleFMapEtaleRestrict B S hS a p hp hrep N M
  have key := modulePullbackFMapEquiv_comp_modulePullbackEtaleTargetComparison
    B S hS a p hp M N
  have hfun : (fun u : (modulePullback B S hS (a ≫ p)).obj M ⟶ N ↦
      modulePullbackEtaleTargetComparison B S hS a p hp M ≫ u) =
      (modulePullbackFMapEquiv B S hS a N ((etaleModulePullback B S hS p hp).obj M)).symm ∘
        moduleFMapEtaleRestrict B S hS a p hp N M ∘
          modulePullbackFMapEquiv B S hS (a ≫ p) N M :=
    funext fun u ↦ Equiv.eq_symm_apply _ |>.2 (key u)
  rw [hfun]
  exact ((Equiv.bijective _).comp hR).comp (Equiv.bijective _)

include hrep in
/-- **The comparison is an isomorphism.**  Composition with it is bijective on morphisms out of
it, so it has a right inverse, and that right inverse is a left inverse by injectivity of
composition with it. -/
theorem isIso_modulePullbackEtaleTargetComparison :
    IsIso (modulePullbackEtaleTargetComparison B S hS a p hp M) := by
  obtain ⟨v, hv⟩ := (bijective_comp_modulePullbackEtaleTargetComparison B S hS a p hp hrep M
    ((modulePullback B S hS a).obj ((etaleModulePullback B S hS p hp).obj M))).2 (𝟙 _)
  have hv' : modulePullbackEtaleTargetComparison B S hS a p hp M ≫ v = 𝟙 _ := hv
  refine ⟨v, hv', ?_⟩
  refine (bijective_comp_modulePullbackEtaleTargetComparison B S hS a p hp hrep M
    ((modulePullback B S hS (a ≫ p)).obj M)).1 ?_
  change modulePullbackEtaleTargetComparison B S hS a p hp M ≫ v ≫
      modulePullbackEtaleTargetComparison B S hS a p hp M =
    modulePullbackEtaleTargetComparison B S hS a p hp M ≫ 𝟙 _
  rw [← Category.assoc, hv', Category.id_comp, Category.comp_id]

include hrep in
/-- **The comparison is bijective on the sections over every chart.** -/
theorem bijective_modulePullbackEtaleTargetComparison_val_app
    (U : SmallEtale B S hS X.1) :
    Function.Bijective
      ((modulePullbackEtaleTargetComparison B S hS a p hp M).val.app (op U)) :=
  have := isIso_modulePullbackEtaleTargetComparison B S hS a p hp hrep M
  SheafOfModules.bijective_iso_hom_val_app
    (asIso (modulePullbackEtaleTargetComparison B S hS a p hp M)) (op U)

end Comparison

end AlgebraicGeometry.Space

end
