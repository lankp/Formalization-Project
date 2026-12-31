/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleTargetModulePullbackComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartBaseChangeEtaleSquareComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleTargetModuleFMapRestriction

/-!
# The pullback of an étale restriction

Let `a : X ⟶ Y` be a morphism of algebraic spaces, `p : Y ⟶ Z` a representable étale morphism and
`M` an `𝒪_Z`-module.

## Main definitions

* `AlgebraicGeometry.Space.modulePullbackEtaleTargetComparison`: the comparison
  `a^* (M|_Y) ⟶ (a ≫ p)^* M`.

## Main results

* `AlgebraicGeometry.Space.isIso_modulePullbackEtaleTargetComparison`: it is an isomorphism.

## References

* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 083K](https://stacks.math.columbia.edu/tag/083K)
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

/-- The comparison `a^* (M|_Y) ⟶ (a ≫ p)^* M` of `𝒪_X`-modules, for `p` étale. -/
noncomputable def modulePullbackEtaleTargetComparison :
    (modulePullback B S hS a).obj ((etaleModulePullback B S hS p hp).obj M) ⟶
      (modulePullback B S hS (a ≫ p)).obj M :=
  (modulePullbackFMapEquiv B S hS a ((modulePullback B S hS (a ≫ p)).obj M)
      ((etaleModulePullback B S hS p hp).obj M)).symm
    (moduleFMapEtaleRestrict B S hS a p hp ((modulePullback B S hS (a ≫ p)).obj M) M
      (modulePullbackChartFMap B S hS (a ≫ p) M))

/-- The transpose of the comparison is the restriction of the unit `M ⟶ (a ≫ p)_* (a ≫ p)^* M`. -/
theorem modulePullbackHomFMap_modulePullbackEtaleTargetComparison :
    modulePullbackHomFMap B S hS a ((etaleModulePullback B S hS p hp).obj M)
        ((modulePullback B S hS (a ≫ p)).obj M)
        (modulePullbackEtaleTargetComparison B S hS a p hp M) =
      moduleFMapEtaleRestrict B S hS a p hp ((modulePullback B S hS (a ≫ p)).obj M) M
        (modulePullbackChartFMap B S hS (a ≫ p) M) :=
  (modulePullbackFMapEquiv B S hS a _ _).apply_symm_apply _

/-- The comparison carries the section `modulePullbackChartSection` for `a` to that for `a ≫ p`. -/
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

/-- Under the correspondence of morphisms out of a pullback with morphisms along a morphism of
algebraic spaces, composition with the comparison is `moduleFMapEtaleRestrict`. -/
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
  refine Eq.trans (SheafOfModules.comp_val_app_apply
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
/-- Composition with the comparison is a bijection on morphisms to every module. -/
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
/-- For `p` étale and representable, the comparison `a^* (M|_Y) ⟶ (a ≫ p)^* M` is an isomorphism. -/
theorem isIso_modulePullbackEtaleTargetComparison :
    IsIso (modulePullbackEtaleTargetComparison B S hS a p hp M) :=
  isIso_of_coyoneda_map_bijective _
    (bijective_comp_modulePullbackEtaleTargetComparison B S hS a p hp hrep M)

include hrep in
/-- For `p` étale and representable, the comparison is bijective on the sections over every
chart. -/
theorem bijective_modulePullbackEtaleTargetComparison_val_app
    (U : SmallEtale B S hS X.1) :
    Function.Bijective
      ((modulePullbackEtaleTargetComparison B S hS a p hp M).val.app (op U)) :=
  have := isIso_modulePullbackEtaleTargetComparison B S hS a p hp hrep M
  SheafOfModules.bijective_iso_hom_val_app
    (asIso (modulePullbackEtaleTargetComparison B S hS a p hp M)) (op U)

end Comparison

end AlgebraicGeometry.Space
